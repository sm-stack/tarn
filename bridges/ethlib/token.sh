#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=1
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$HOME/.foundry/bin:$PATH"
export CARGO_TARGET_DIR="$PWD/.lake/cargo"
mkdir -p .lake/token
cargo build --locked --release --manifest-path ../../Cargo.toml --bin tarn
lake build +Main
lake env lean --run ../../tests/erc20/formal/Export.lean > .lake/token/token.graph
.lake/cargo/release/tarn lean .lake/token/token.graph .lake/token Witness --verify-ir
cmp .lake/token/Witness.lean Witness.lean
lake build +Spec
