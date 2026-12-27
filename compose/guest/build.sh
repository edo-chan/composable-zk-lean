#!/bin/bash
# Build in a separate copy of the original probe, after running its rebuild.sh.
# Argument 1 is the path to that copy, with its obj, Rust, and GCC directories.
set -euo pipefail
export T="$(cd "${1:?Expected a disposable copy of the rebuilt Lean probe}" && pwd)"
cd "$(dirname "$0")"
source_dir=$PWD
lean="${LEAN:-lean}"
"$lean" Export.lean
cd "$T"
test -x cache/debug/host-kernel
test -f obj/entry.o
# Verify the unchanged linked kernel before reusing its object files.
if ! cmp -s guest/src/main.rs "$source_dir/main.rs"; then
    echo '1ce114f6f9968e6f6b6eaf64ac1c025918f2ec19cd8988f3a4d93df9bb374ee7  guest.bin' | shasum -a 256 -c -
fi
cp "$source_dir/main.rs" guest/src/main.rs
: >premise.bin
dd if=/dev/zero of=parent-id.bin bs=32 count=1 2>/dev/null
for n in 0 1 2; do
    cp "$source_dir/check-$n.bin" statement.bin
    cp "$source_dir/claim-$n.bin" conclusion.bin
    ./linkguest >guest-id.log || { cat guest-id.log lastbuild.log >&2; exit 1; }
    id=$(awk '/^Guest ID /{print $3}' guest-id.log)
    [[ $id =~ ^[[:xdigit:]]{64}$ ]]
    echo "Stage $n  $id"
    printf '%s\n' "$id" > "$source_dir/image-$n.txt"
    cp guest.bin "$source_dir/guest-$n.bin"
    printf %s "$id" | xxd -r -p >parent-id.bin
    cp conclusion.bin premise.bin
done
