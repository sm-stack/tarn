#!/bin/sh
# Run from the repository root. Keep discovered witnesses outside the tree.
set -eu
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=4 RAYON_NUM_THREADS=2
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd formal
lake build Tarn Tarn.Tx.Generate Tarn.Tx.Segments
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
fixtures=../tests/stress/windows
for name in Nested Scalar Turn Mixed; do
  lake env lean -j1 -R "$fixtures" -o "$tmp/$name.olean" "$fixtures/$name.lean"
  lake env lean -j1 --run "$fixtures/$name.lean" > "$tmp/Proof.lean"
  cat "$fixtures/Proof.inc" >> "$tmp/Proof.lean"
  lake env lean -j1 "$tmp/Proof.lean"
done

# Exercise the real export driver with an empty return. Its first layout
# forces an offset redraw and leaves another stale local sidecar behind.
mkdir -p "$tmp/src" "$tmp/out"
cat > "$tmp/Main.lean" <<'LEAN'
import Tarn
open Tarn.Surface
def dispatch : Tx (List Nat) := tarn_do
  return []
plain_kernel dispatch
LEAN
lake env lean -j1 -R "$tmp" -o "$tmp/Main.olean" "$tmp/Main.lean"
sed -e 's/@PACK@/false/g' -e 's/@ENTRY@/dispatch/g' -e 's/@NAMESPACE@/Verified/g' \
    -e 's/@IMMUTABLE_BYTES@/0/g' ../src/project/TxExport.lean > "$tmp/src/TxExport.lean"
cat > "$tmp/src/optimizer" <<'SH'
#!/bin/sh
set -eu
test ! -e ../out/Witness.local
case "$*" in
  *"--zero-offset 65535")
    echo stale > ../out/Witness.local
    printf '%0131072d' 0 > ../out/Witness.hex ;;
  *"--zero-offset 16777215")
    echo 00 > ../out/Witness.hex
    cp ../out/Witness.graph ../out/Witness.ir
    echo "0 is 0 |" > ../out/Witness.facts
    touch ../out/Witness.lean ../out/Witness.price ;;
  *) exit 2 ;;
esac
SH
chmod +x "$tmp/src/optimizer"
echo stale > "$tmp/out/Witness.local"
lake env sh -c '
  cd "$1/src" && lean -j1 --run TxExport.lean ./optimizer lean ../out/Witness.graph ../out Witness --fast
' sh "$tmp"
test ! -e "$tmp/out/Witness.local"
grep -q 'def witness' "$tmp/out/Witness.lean"
