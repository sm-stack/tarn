#!/usr/bin/env bash
# Reuse an approved fixture, its stock build and two stock Anvil receipts.
# Create a separate patched tree. Never edit the upstream checkout.
set -euo pipefail
sources=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$sources/../../.." && pwd)
cd "$root/.context/heldout/ziren-compact"
export ADDER_MODULES="$root/.context/ziren-compact-replay"
python3 "$sources/project.py" check "$ADDER_MODULES"
export APPROVED="$sources/modules.txt" BASELINE="$PWD/baseline"
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 PYTHONDONTWRITEBYTECODE=1
: "${SOLC:?set SOLC to the solc 0.8.30 binary}"
reports=${1:-/tmp/adder-dx/f2c}
[[ $(shasum -a 256 proof/raw.bin | cut -d' ' -f1) == 3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa ]]
rpc=http://127.0.0.1:18947
[[ $(cast chain-id --rpc-url "$rpc") == 31337 ]]
cast rpc --rpc-url "$rpc" anvil_nodeInfo | jq -e '.hardFork|ascii_downcase=="osaka"' >/dev/null
account=$(cast rpc --rpc-url "$rpc" eth_accounts | jq -r '.[0]')
pin=f7fcb145efb4602369ab3a2282e166612286e3f9
[[ $(git -C upstream rev-parse HEAD) == "$pin" ]]
run=$(mktemp -d "$PWD/recheck.XXXXXXXX")
cp "$APPROVED" "$run/modules.txt"
export APPROVED="$run/modules.txt"
echo "$run"
if [[ $reports == --stock ]]; then
  export BASELINE="$run/stock"
  [[ -z $(git -C upstream status --porcelain) ]]
  python upstream/scripts/build-native.py --fixtures proof --out "$BASELINE" --solc "$SOLC" > "$run/stock.log"
  for mode in raw zero; do
    flags=()
    if [[ $mode == zero ]]; then flags=(--zero-runs); fi
    python upstream/contracts/ziren-shrink-verifier/native/measure.py \
    --build "$BASELINE" --fixtures proof --rpc "$rpc" --capped-osaka --skip-checkpoints \
    --out "$run/$mode.json" "${flags[@]+"${flags[@]}"}" > "$run/stock-$mode.log"
  done
else
  cp "$reports/raw.json" "$reports/zero.json" "$run/"
fi
mkdir "$run/upstream" "$run/build"
git -C upstream archive "$pin" contracts/ziren-shrink-verifier scripts/build-native.py |
  tar -xf - -C "$run/upstream"
(cd "$run/upstream" && patch -p1 < "$sources/opsuccinct.patch")
cp "$sources"/{adder_profile,adder_whir,compare_adder}.py "$run/upstream/contracts/ziren-shrink-verifier/native/"
ln -s "$BASELINE/compiler-cache" "$run/build/compiler-cache"
ziren_auxiliary() {
  case "$1" in
    paths|openings|complements|powers|basis|lambdas|matrix|folds) return 0 ;;
    unpack|tensor|series|join|enable|mix|diffuse|cubes|partial|diagonal) return 0 ;;
    arithmetic|convolution|batch|step|witness|claim|expand|final) return 0 ;;
    sample|challenge|grind|indices|pairs|mono|affine|fast) return 0 ;;
    *) return 1 ;;
  esac
}
extra=0
while read -r name entry digest; do
  out="$ADDER_MODULES/$name/.adder/out/$name"
  [[ $(xxd -r -p "$out.hex" | shasum -a 256 | cut -d' ' -f1) == "$digest" ]]
  if ziren_auxiliary "$name"; then
    cast send --rpc-url "$rpc" --from "$account" --unlocked --json \
      --create "0x$(cat "$out.creation.hex")" > "$run/$name.json"
    gas=$(jq -r .gasUsed "$run/$name.json")
    extra=$((extra+gas))
    address=$(jq -er .contractAddress "$run/$name.json")
    export "$(echo "$name" | tr a-z A-Z)=$address"
  fi
done < "$APPROVED"
python "$run/upstream/scripts/build-native.py" --fixtures proof --out "$run/build" --solc "$SOLC" > "$run/compiler.log"
native=$run/upstream/contracts/ziren-shrink-verifier/native
for mode in raw zero; do
  flags=()
  if [[ $mode == zero ]]; then flags=(--zero-runs); fi
  result=$run/candidate-$mode.json
  python "$native/measure.py" --build "$run/build" --fixtures proof --rpc "$rpc" \
    --capped-osaka --skip-checkpoints --out "$result" "${flags[@]+"${flags[@]}"}" > "$run/$mode.log"
  jq --argjson extra "$extra" '{transport, full_verification_transaction_gas,
    full_verification_execution_gas, deployment_including_auxiliaries:(.total_deployment_gas+$extra)}' "$result"
done
while read -r name entry digest; do
  if ziren_auxiliary "$name"; then
    address=$(jq -er .contractAddress "$run/$name.json")
  elif [[ $name == aggregate ]]; then
    address=$(jq -er .closing_module_address "$run/candidate-raw.json")
  else
    index=$(jq -er --arg n "$name" '.kernels|map(.name)|index($n)' "$run/build/native.json")
    address=$(jq -er ".[$index].address" "$run/build/deployments.json")
  fi
  cast code --rpc-url "$rpc" "$address" | sed 's/^0x//' > "$run/$name.deployed"
  [[ $(xxd -r -p "$run/$name.deployed" | shasum -a 256 | cut -d' ' -f1) == "$digest" ]]
  for mode in raw zero; do
    verifier=$(jq -r .entry_address "$run/candidate-$mode.json")
    actual=$(cast call --rpc-url "$rpc" "$verifier" "${name}Hash()(bytes32)")
    [[ $actual == "$(cast keccak "0x$(cat "$run/$name.deployed")")" ]]
  done
done < "$APPROVED"
python "$native/compare_adder.py" proof "$run"
python "$sources/attest.py" "$run"
forge test --root "$run" --fork-url "$rpc" --use "$SOLC" --offline --threads 2
