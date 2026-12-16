#!/bin/bash
set -eu
root=$(cd ../.. && pwd)
dir=$(mktemp -d "${TMPDIR:-/tmp}/broadcaster-profile.XXXXXX")
trap 'rm -rf "$dir"' EXIT
mkdir -p "$dir/.adder"
cp -R src fixtures "$dir/"
cp .adder/shallow.bin .adder/embedded.bin "$dir/fixtures/"
cp -R .adder/out "$dir/.adder/"
sed "s|^adder_path = .*|adder_path = \"$root\"|" Adder.toml .adder/profile.toml > "$dir/Adder.toml"
cd "$dir"
"$root/target/release/adder" profile
