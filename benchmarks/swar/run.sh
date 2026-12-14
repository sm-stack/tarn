#!/bin/bash
# macOS. Keep each proof project and its timing report for inspection.
set -euo pipefail
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
export TMPDIR=/tmp/adder-dx/w1
mkdir -p "$TMPDIR"
work=$(mktemp -d "$TMPDIR/bench.XXXXXXXX")
echo "Results in $work"
export PATH="$PWD/target/release:$PATH"

# A separate process group for each build, including Lake's workers.
set -m
guard() {
    local pid
    "$@" &
    pid=$!
    while kill -0 "$pid" 2>/dev/null; do
        if ! ps -axo pgid=,rss= | awk -v group="$pid" '
            $1 == group { total += $2; if ($2 > 6*1024*1024) large = 1 }
            END { exit (large || total > 8*1024*1024) }'; then
            kill -KILL -- "-$pid" || true
            echo "RSS limit reached for $*" >&2
            return 1
        fi
        sleep 0.1
    done
    wait "$pid"
}

guard make build
guard make lean
guard rustc --edition 2021 -L dependency=target/release/deps \
    --extern evmrun=target/release/libevmrun.rlib benchmarks/swar/measure.rs -o "$work/measure"

for name in BabyScalar BabyPacked FalconScalar FalconPacked BinaryScalar BinaryPacked; do
    dir="$work/$name"
    mkdir -p "$dir/src"
    cp "benchmarks/swar/$name.lean" "$dir/src/Main.lean"
    cat > "$dir/Adder.toml" <<MANIFEST
name = "bench"
entry = "compute"
adder_path = "$PWD"
max_heartbeats = 12000000
kernel_seconds = 120
MANIFEST
    pushd "$dir" >/dev/null
    for action in build verify audit; do
        echo "$name $action"
        args=("$action")
        if [[ $action == build ]]; then args+=(--fast); fi
        if [[ $action == audit ]]; then args+=(.adder/out/bench.hex); fi
        log="$work/$name.$action"
        guard /usr/bin/time -l adder "${args[@]}" > "$log" 2>&1 || {
            cat "$log" >&2
            exit 1
        }
        grep -E 'Runtime |Axioms |Audit passed| real |maximum resident set size' "$log"
    done
    grep -Fq 'Axioms [propext, Quot.sound]' "$work/$name.verify"
    grep -Fq 'Axioms [propext, Quot.sound]' "$work/$name.audit"
    grep -Fq 'kernel replay passed' "$work/$name.audit"
    popd >/dev/null
done
guard "$work/measure" "$work"
