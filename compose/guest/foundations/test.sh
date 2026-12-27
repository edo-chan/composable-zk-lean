#!/bin/bash
# Run the shared guest checks against these files without replacing the implication chain.
set -euo pipefail
cd "$(dirname "$0")"
: "${RISC0_SERVER_PATH:?Set RISC0_SERVER_PATH to the RISC Zero 3.2 r0vm executable}"
unset RISC0_DEV_MODE
lean="${LEAN:-lean}"
work=$(mktemp -d "$PWD/.check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
fixture="$work/compose/guest"
mkdir -p "$fixture/native" "$work/receipts/lean-risc0-4.19.0"
cp ../native/{Cargo.toml,Cargo.lock} "$fixture/native/"
cp -R ../native/{src,tests} "$fixture/native/"
cp ../../../receipts/lean-risc0-4.19.0/wrongapp.in "$work/receipts/lean-risc0-4.19.0/"
cp guest-*.bin Export.lean "$fixture/"
cat >> "$fixture/Export.lean" <<'LEAN'

-- Close both assumptions with the actual preceding proofs.
example (A B C : Prop) (ab : ∀ P : Prop → Prop, P A → P B)
    (bc : ∀ P : Prop → Prop, P B → P C) : ∀ P : Prop → Prop, P A → P C :=
  leibnizTrans (leibnizSymm leibnizRefl) A B C ab bc
LEAN
(cd "$fixture" && "$lean" Export.lean)
for f in check-*.bin claim-*.bin term-*.in; do
    cmp "$f" "$fixture/$f"
done
cargo +stable test --release --locked --manifest-path "$fixture/native/Cargo.toml" --test guest -- --nocapture
