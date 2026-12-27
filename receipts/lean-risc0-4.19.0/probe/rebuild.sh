#!/bin/bash
# Run in a disposable copy of probe with dependencies present as described in README.
set -euo pipefail
export T="$PWD"
source ./paths
export LC_ALL=C
test "$(git -C lean4 rev-parse HEAD)" = 6caaee842e9495688c1567e78c0e68dbb96942aa
test -f claim.bin
test ! -e obj
mkdir -p obj logs
cargo build --locked --manifest-path host/Cargo.toml -q &
host_pid=$!
cat units.txt <(printf '%s\n' entry.cpp shim.cpp) | xargs -P 6 -n 1 ./buildone
test "$(find obj -name '*.o' | wc -l)" -eq 51
$CC -std=gnu11 $COMMON -c slice.c -o obj/slice.o
wait "$host_pid"
./linkguest
