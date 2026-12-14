#!/bin/sh
# Run from the checkout after building Adder. Each run gets fresh project proofs.
set -eu
root=$PWD
adder="$root/target/release/adder"
src="$root/docs/design/ziren-compact"
work=$(mktemp -d "${TMPDIR:-/tmp}/whir.XXXXXXXX")
echo "Projects in $work"
for variant in hot separate; do
    dir="$work/$variant"
    mkdir -p "$dir/src"
    if [ "$variant" = hot ]; then cap=174; else cap=132; fi
    {
        sed '/^def verifyPowers/,$d' "$src/Powers.lean"
        sed -n '/^def spread /,/^$/p' "$src/Folds.lean" | sed 's/^def spread/@[plain_fn] def spread/'
        cat <<'LEAN'
def bench (cd : Call) : May (List Word) := do
  let n := cd 0
  let shift := cd 32
  let mut x := 0
  for i in [0:n] do
    x := x + power i shift
  return [spread x]
LEAN
    } > "$dir/src/Main.lean"
    cat > "$dir/Adder.toml" <<TOML
name = "$variant"
entry = "bench"
adder_path = "$root"

[build]
max_proof_weight = $cap

[[test]]
name = "7 powers"
args = [7, 7]
returns = ["0x100000000d47b7b49"]

[[test]]
name = "64 powers"
args = [64, 0]
returns = ["0xf000000006a33f354"]
TOML
    (
        cd "$dir"
        "$adder" build --fast
        "$adder" profile
        if [ "$(uname)" = Darwin ]; then
            /usr/bin/time -l "$adder" verify
        else
            /usr/bin/time -v "$adder" verify
        fi
        "$adder" audit
    )
done
