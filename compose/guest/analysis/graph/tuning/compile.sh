#!/bin/bash
# Compile a separate RV32 object set after the standard snapshot loader is built.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
probe_source="$here/../../../../.."/receipts/lean-risc0-4.19.0/probe
export LC_ALL=C
source ./paths
export COMMON="${COMMON/ -Os / -O2 }"
[[ "$COMMON" == *' -O2 '* ]]
mkdir tuned
cp "$here/hot-symbols.txt" tuned/
case "$1" in
    stock) ;;
    expression-cache)
        patch -s -o tuned/replace_fn.cpp lean4/src/kernel/replace_fn.cpp < "$here/expression-cache.patch" ;;
    *) exit 2 ;;
esac
compile_unit() {
    local src="$1" unit="${1#lean4/src/}"
    unit=${unit//\//_}
    if [[ "$unit" == kernel_replace_fn.cpp && -f tuned/replace_fn.cpp ]]; then src=tuned/replace_fn.cpp; fi
    "$CXX" -std=c++17 $COMMON -c "$src" -o "tuned/${unit%.cpp}.o"
}
export -f compile_unit
cat "$probe_source/units.txt" <(printf '%s\n' entry.cpp shim.cpp) |
  xargs -P 4 -n 1 bash -c 'compile_unit "$1"' _
CFLAGS=${COMMON/-fno-threadsafe-statics/}
"$CC" -std=gnu11 ${CFLAGS/-fno-use-cxa-atexit/} \
    -c "$probe_source/slice.c" -o tuned/slice.o
test "$(find tuned -name '*.o' | wc -l)" -eq 52
