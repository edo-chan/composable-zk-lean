#!/bin/bash
# Run with a disposable Lean 4.19 probe and the Mathlib checkout used by replay.sh.
set -euo pipefail
export T="$(cd "${1:?Expected disposable rebuilt probe}" && pwd)"
mathlib="$(cd "${2:?Expected pinned Mathlib checkout}" && pwd)"
here="$(cd "$(dirname "$0")" && pwd)"
compose="$here/../.."
cd "$T"
test -x cache/debug/host-kernel
test -f obj/entry.o
test -f lean4/src/kernel/environment.cpp
cp "$compose/../receipts/lean-risc0-4.19.0/probe/shim.cpp" .
patch -s -p1 <"$here/bool.patch"
if test -f obj/shim.o; then unlink obj/shim.o; fi
./buildone shim.cpp
test -s obj/shim.o
work="$(mktemp -d "$T/analysis.XXXXXXXX")"
"$compose/analysis/replay.sh" "$work/export" "$mathlib"
cat "$compose/site/public/analysis/Sequences.lean" "$compose/analysis"/{Consequences,Replay}.lean | cmp - "$compose/site/public/examples/analysis/Sequences.lean"
cp "$here"/{entry.cpp,decode.h} .
cp "$here/main.rs" guest/src/main.rs
rm -f obj/entry.o
./buildone entry.cpp
test -s obj/entry.o
: >premise.bin
dd if=/dev/zero of=parent-id.bin bs=32 count=1 2>/dev/null
for stage in 0 1; do
    n=$((stage*25))
    source="$work/export/$n"
    cp "$source.env" imports.bin
    cp "$source.check" statement.bin
    cp "$source.type" conclusion.bin
    ./linkguest >"$work/id"
    id="$(awk '/^Guest ID /{print $3}' "$work/id")"
    [[ $id =~ ^[0-9a-f]{64}$ ]]
    printf '%s\n' "$id" >"$work/image-$stage.txt"
    cp guest.bin "$work/guest-$stage.bin"
    cp conclusion.bin "$work/claim-$stage.bin"
    cp "$work/export/term-$stage.in" "$work/"
    printf %s "$id" | xxd -r -p >parent-id.bin
    cp conclusion.bin premise.bin
done
# Compare against public image IDs and conclusions before exposing local outputs.
for file in "$work"/{image-*.txt,claim-*.bin}; do
    cmp "$file" "$here/$(basename "$file")"
done
cp "$work"/guest-*.bin "$here/"
cp "$work"/term-*.in "$compose/site/public/examples/analysis/"
echo "Reproduced both analysis guests in $work"
