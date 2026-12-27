#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p ../site/public/tools
export RUSTFLAGS="-C link-arg=--max-memory=402653184 -C link-arg=-zstack-size=4194304"
cargo build --target wasm32-unknown-unknown --release --locked
cp "${CARGO_TARGET_DIR:-target}/wasm32-unknown-unknown/release/lemma_check.wasm" ../site/public/tools/check.wasm
