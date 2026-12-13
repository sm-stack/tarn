#!/usr/bin/env bash
# Rebuild each held-out source in isolation. Test the hash on decoded bytes.
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$sources/../../.." && pwd)
adder=$root/target/release/adder
export LEAN_NUM_THREADS=3 CHECK_JOBS=2
work=$root/.context/ziren-compact-replay
if (( $# > 1 )) || { (( $# == 1 )) && ! cut -d' ' -f1 "$sources/modules.txt" | grep -Fxq -- "$1"; }; then
  echo "Usage: $0 [module from modules.txt]" >&2
  exit 2
fi
mkdir -p "$work"
while read -r name entry expected; do
  if [[ $# -gt 0 && $1 != "$name" ]]; then continue; fi
  mkdir -p "$work/$name/src"
  cd "$work/$name"
  cp "$sources/${entry#verify}.lean" src/Main.lean
  case "$name" in
    binding) cp "$sources"/{Sponge,Poseidon,Wire}.lean src/ ;;
    absorb) cp "$sources"/{Transcript,Extension}.lean src/ ;;
    seed|start) cp "$sources"/{Draw,Transcript,Extension}.lean src/ ;;
    rounds) cp "$sources"/{Geometry,Transcript,Extension}.lean src/ ;;
    fractions|complements|mle|lambdas|matrix|basis|folds)
      # Identical arithmetic. Only the shared call boundaries differ.
      sed 's/^def minus/@[plain_fn] def minus/' "$sources/Extension.lean" > Extension.tmp
      if [[ $name == fractions ]]; then
        sed 's/^@\[plain_fn\] def mul/def mul/' Extension.tmp > src/Extension.lean
      else
        sed 's/^def plus/@[plain_fn] def plus/' Extension.tmp > src/Extension.lean
      fi
      ;;
  esac
  cat > Adder.toml <<EOF
name = "$name"
entry = "$entry"
adder_path = "$root"
optimizer_runs = 200
proof_split_segments = 24
EOF
  "$adder" build --fast
  if [[ $name == binding || $name == openings || $name == absorb ]]; then
    # The default rewrite certificates do not replay for these two sources.
    (cd .adder && "$adder" lean Export.graph out "$name" --runs 200 --turns 8 \
      --beam 1 --moves 1 --swap 1 --again 0 --hot 0 --simplify 0 --shapes 0)
    # Replace the fast build's creation wrapper along with its runtime.
    hex=$(cat ".adder/out/$name.hex")
    printf '61%04x80600a5f395ff3%s' "$((${#hex}/2))" "$hex" > ".adder/out/$name.creation.hex"
  fi
  runtime=.adder/out/$name.hex
  actual=$(xxd -r -p "$runtime" | shasum -a 256 | cut -d' ' -f1)
  [[ $actual == "$expected" ]] || { echo "Runtime mismatch for $name" >&2; exit 1; }
  "$adder" verify
  cd "$work"
  zsh "$sources/tamper.sh" "$name"
done < "$sources/modules.txt"
