#!/bin/sh
# Reproduce the checked-in runtime without replacing it.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --locked --release --manifest-path ../../Cargo.toml --bin tarn
make -C ../../tests/erc20 regen
cmp ../../tests/erc20/out/Witness.lean Witness.lean
cmp ../../tests/erc20/out/Prologue.lean Creation.lean
lake build +Bridge.Token
