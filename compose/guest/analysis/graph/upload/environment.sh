#!/bin/bash
# Run in compose with an audited Mathlib checkout and a new output file.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEMMA_UPLOAD_ENV="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"
[[ ! -e "$LEMMA_UPLOAD_ENV" && ! -L "$LEMMA_UPLOAD_ENV" ]]
export LEAN_REPLAY_OUT="$work"
export PATH="$PWD/../.tools/lean/bin:$PATH"
bash analysis/check-audit.sh > "$work/Sequences.lean"
cmp "$work/Sequences.lean" site/public/analysis/Sequences.lean
cat analysis/Consequences.lean analysis/Replay.lean "$here/Environment.lean" >> "$work/Sequences.lean"
cmp analysis/lean-toolchain "$1/lean-toolchain"
cd "$1"
[[ $(git rev-parse HEAD) == c44e0c8ee63ca166450922a373c7409c5d26b00b ]]
git diff --exit-code HEAD -- Mathlib lakefile.lean lake-manifest.json lean-toolchain
lake env lean --version | grep -F 'version 4.19.0,' | grep -F 'commit 6caaee842e94'
lake env lean -DwarningAsError=true -DautoImplicit=false --root="$work" "$work/Sequences.lean"
