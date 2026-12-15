#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
adder=${ADDER:-../../../../target/release/adder}
"$adder" test
"$adder" build -j 2 --opt-jobs 2
# A second copy would still pass both value tests. Count the exported
# body and its call before any backend common-subexpression elimination.
graph=.adder/Export.graph
test "$(grep -c '^wmul ' "$graph")" = 1
test "$(grep -c '^aget ' "$graph")" = 1
test "$(grep -c '^XL .* w ' "$graph")" = 1
# Check the selected runtime as well as the fast build used by adder test.
evmrun=${EVMRUN:-../../../../target/release/evmrun}
check_call() {
    data=$(printf '%064x%064x' "$1" 7)
    expected=$(printf '%064x' "$2")
    result=$("$evmrun" call .adder/out/condjoin.hex "$data")
    case "$result" in
        "ret=$expected gas="*" err=none") ;;
        *) echo "flag $1 returned $result" >&2; exit 1 ;;
    esac
}
check_call 0 99
check_call 1 288
"$adder" verify -j 2
"$adder" audit -j 2
