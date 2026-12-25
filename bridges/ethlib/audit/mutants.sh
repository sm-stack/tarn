#!/bin/sh
# What `tarn audit --ethlib` has to refuse, run in tests/permit after an audit
# there: the seven codes of PermitMutants.lean, one of which calls an address
# other than 1. The audit scans out/Witness.hex before any proof, so each
# stands there for the length of its audit.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tarn=$here/../../../target/release/tarn
(cd out/ethlib && lake env lean -M4096 "$here/PermitMutants.lean")
(cd out/ethlib && lake env lean -M4096 --run "$here/PermitMutants.lean") > out/mutants.txt
cp out/Witness.hex out/Witness.kept
trap 'mv out/Witness.kept out/Witness.hex' EXIT
trap 'exit 1' HUP INT TERM
count=0
while IFS='|' read -r code name says; do
  printf '%s\n' "$code" > out/Witness.hex
  if "$tarn" audit --ethlib < /dev/null > out/ethlib.log 2>&1; then
    echo "accepted: $name" >&2; exit 1
  fi
  if ! grep -qF "$says" out/ethlib.log; then
    echo "$name: refused for another reason" >&2; cat out/ethlib.log >&2; exit 1
  fi
  echo "refused: $name"
  count=$((count + 1))
done < out/mutants.txt
test "$count" -eq 7
