#!/usr/bin/env bash
# Rebuild each held-out source in isolation. Test the hash on decoded bytes.
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$sources/../../.." && pwd)
adder=$root/target/release/adder
export LEAN_NUM_THREADS=2 CHECK_JOBS=2
work=$root/.context/ziren-compact-replay
if (( $# > 1 )) || { (( $# == 1 )) && ! cut -d' ' -f1 "$sources/modules.txt" | grep -Fxq -- "$1"; }; then
  echo "Usage: $0 [module from modules.txt]" >&2
  exit 2
fi
mkdir -p "$work"
while read -r name entry expected; do
  if [[ $# -gt 0 && $1 != "$name" ]]; then continue; fi
  python3 "$sources/project.py" stage "$work" "$name"
  cd "$work/$name"
  cat > Adder.toml <<EOF
name = "$name"
entry = "$entry"
adder_path = "$root"
optimizer_runs = 200
proof_split_segments = 24
EOF
  "$adder" build --fast
  if [[ $name == binding || $name == openings || $name == absorb || $name == mono ]]; then
    # The default rewrite certificates do not replay for these sources.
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
