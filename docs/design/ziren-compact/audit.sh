#!/usr/bin/env bash
# Recheck each theorem against bytes captured by measure.sh on Anvil.
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$sources/../../.." && pwd)
run=$(cd "${1:?provide the run directory printed by measure.sh}" && pwd)
export LEAN_NUM_THREADS=2 CHECK_JOBS=2
cmp "$run/modules.txt" "$sources/modules.txt"
python3 "$sources/project.py" check "$root/.context/ziren-compact-replay"
while read -r name entry hash; do
  cd "$root/.context/ziren-compact-replay/$name"
  [[ $(xxd -r -p "$run/$name.deployed" | shasum -a 256 | cut -d' ' -f1) == "$hash" ]]
  "$root/target/release/adder" audit "$run/$name.deployed"
done < "$run/modules.txt"
