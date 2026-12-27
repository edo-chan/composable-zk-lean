#!/bin/bash
# Share the original kernel, guest code and build procedure. Only the exported statements differ.
set -euo pipefail
probe="$(cd "${1:?Expected a disposable copy of the rebuilt Lean probe}" && pwd)"
cd "$(dirname "$0")"
export LEAN="${LEAN:-lean}"
work=$(mktemp -d "$PWD/.export.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp ../build.sh ../main.rs Export.lean "$work/"
"$work/build.sh" "$probe"
for stage in 0 1 2; do
    cmp "$work/image-$stage.txt" "image-$stage.txt"
    cmp "$work/claim-$stage.bin" "claim-$stage.bin"
done
cp "$work"/{guest-*.bin,check-*.bin,term-*.in} .
