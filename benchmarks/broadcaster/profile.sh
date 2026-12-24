#!/bin/bash
set -eu
root=$(cd ../.. && pwd)
dir=$(mktemp -d "${TMPDIR:-/tmp}/broadcaster-profile.XXXXXX")
trap 'rm -rf "$dir"' EXIT
mkdir -p "$dir/.tarn"
cp -R src fixtures "$dir/"
cp .tarn/shallow.bin .tarn/embedded.bin "$dir/fixtures/"
cp -R .tarn/out "$dir/.tarn/"
sed "s|^tarn_path = .*|tarn_path = \"$root\"|" Tarn.toml .tarn/profile.toml > "$dir/Tarn.toml"
cd "$dir"
"$root/target/release/tarn" test --profile
