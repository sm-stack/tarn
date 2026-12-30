#!/bin/bash
set -eu
for input in fixtures/mainnet-slot-2.bin .tarn/shallow.bin .tarn/embedded.bin; do
    echo "$input"
    ../../target/release/evmrun call out/Witness.hex "$(xxd -p "$input" | tr -d '\n')"
done
