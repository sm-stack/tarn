#!/bin/bash
set -eu
port=${PORT:-18789}
export RPC=http://127.0.0.1:$port
anvil --hardfork osaka --port "$port" --silent &
pid=$!
trap 'kill "$pid" 2>/dev/null || true' EXIT
for i in {1..50}; do
  kill -0 "$pid"
  if cast chain-id --rpc-url "$RPC" >/dev/null 2>&1; then break; fi
  sleep .1
done
kill -0 "$pid"
cargo run --release -p bench -- broadcaster-measure
(cd "${TMPDIR:-/tmp}/adder-bench/broadcaster-forge" && forge test --use 0.8.30)
