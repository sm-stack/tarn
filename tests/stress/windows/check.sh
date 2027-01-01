#!/bin/sh
# Run from the repository root. Keep discovered witnesses outside the tree.
set -eu
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=4 RAYON_NUM_THREADS=2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd formal
lake build Tarn.Tx.Generate Tarn.Tx.Segments
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
fixtures=../tests/stress/windows
for name in Nested Scalar Turn Mixed; do
  lake env lean -j1 -R "$fixtures" -o "$tmp/$name.olean" "$fixtures/$name.lean"
  lake env lean -j1 --run "$fixtures/$name.lean" > "$tmp/Proof.lean"
  cat "$fixtures/Proof.inc" >> "$tmp/Proof.lean"
  lake env lean -j1 "$tmp/Proof.lean"
done
