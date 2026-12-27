#!/bin/bash
# Build the browser prover in an isolated directory. Embed each Lean guest and its exported conclusion.
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
guest="$base/../guest"
public="${LEMMA_ENGINE_OUT:-$base/../site/public/engine}"
mkdir -p "$public"
public=$(cd "$public" && pwd)
work="$(mktemp -d "${TMPDIR:-/tmp}/lean-web-build.XXXXXXXX")"
echo "Building in $work"
cp -R prover "$work/"
mkdir -p "$work/prover/foundations" "$work/prover/analysis"
for stage in 0 1; do
    cp "$guest/analysis/guest-$stage.bin" "$guest/analysis/claim-$stage.bin" "$work/prover/analysis/"
done
for stage in 0 1 2; do
    cp "$guest/guest-$stage.bin" "$guest/claim-$stage.bin" "$work/prover/"
    cp "$guest/foundations/guest-$stage.bin" "$guest/foundations/claim-$stage.bin" "$work/prover/foundations/"
done
cd "$work"

# Patch private copies of the exact crates. Never alter the Cargo cache.
prepare_crate() {
    local name="$1" hash="$2" out="$3" diff="$4"
    local cache="${CARGO_HOME:-$HOME/.cargo}/registry/cache"
    local archive="$work/$name.crate"
    local files=("$cache"/index.crates.io-*/"$name.crate")
    if [[ -f "${files[0]}" ]]; then
        cp "${files[0]}" "$archive"
    else
        curl -fsSL "https://static.crates.io/crates/$diff/$name.crate" -o "$archive"
    fi
    echo "$hash  $name.crate" | shasum -a 256 -c -
    tar -xzf "$archive"
    mv "$name" "$out"
    patch -s -d "$out" -p1 < "$base/patches/$diff.diff"
}
prepare_crate nvtx-1.3.0 ad2e855e8019f99e4b94ac33670eb4e4f570a2e044f3749a0b2c7f83b841e52c nvtx nvtx
prepare_crate risc0-sys-1.5.1 5adc13370a09ba9432afcbe69719975eb52029bf2e4b45242b7a7fceffd1f0f4 r0sys risc0-sys

# Rust 1.94.0 with rust-src and Emscripten 7.0.5 on PATH.
emcc --version
rustc --version
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$work/target}"
export CARGO_TARGET_WASM32_UNKNOWN_EMSCRIPTEN_RUSTFLAGS="-Ctarget-feature=+atomics,+bulk-memory,+mutable-globals -Cpanic=abort"
export CC_wasm32_unknown_emscripten=emcc CXX_wasm32_unknown_emscripten=em++ AR_wasm32_unknown_emscripten=emar
export CFLAGS_wasm32_unknown_emscripten='-pthread -matomics -mbulk-memory'
export CXXFLAGS_wasm32_unknown_emscripten="$CFLAGS_wasm32_unknown_emscripten"
export EMCC_CORES=4
# Keep the C++ worker pool, the Rust prover pool and three spare pthreads.
# Rebuild std so the pthread-enabled link sees compatible object files.
RUSTC_BOOTSTRAP=1 cargo rustc -Z build-std=std,panic_abort --release --locked \
    --manifest-path prover/Cargo.toml --target wasm32-unknown-emscripten -j 5 -- \
    -C linker=em++ -C link-arg=-O0 -C link-arg=-pthread \
    -C 'link-arg=-sPTHREAD_POOL_SIZE=navigator.hardwareConcurrency+(Module.proverThreads||8)+3' \
    -C link-arg=-sPTHREAD_POOL_SIZE_STRICT=2 -C link-arg=-sDEFAULT_PTHREAD_STACK_SIZE=8388608 \
    -C link-arg=-sALLOW_MEMORY_GROWTH=1 -C link-arg=-sMAXIMUM_MEMORY=4GB \
    -C link-arg=-sINITIAL_MEMORY=256MB -C link-arg=-sSTACK_SIZE=16777216 \
    -C link-arg=-sEXIT_RUNTIME=0 -C link-arg=-sEXPORTED_RUNTIME_METHODS=FS,callMain \
    -C link-arg=-sENVIRONMENT=web,worker
out="$CARGO_TARGET_DIR/wasm32-unknown-emscripten/release"
cp "$out/lean-browser-prover.js" "$public/prover.js"
cp "$out/lean_browser_prover.wasm" "$public/"
if [[ "$public" != "$(cd "$base/../site/public/engine" && pwd)" ]]; then
    cp "$base/../site/public/engine/"{prove.js,worker.js,LICENSE-Lean.txt} "$public/"
fi
