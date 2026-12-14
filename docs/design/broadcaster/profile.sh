#!/bin/bash
set -eu
root=$(cd ../../.. && pwd)
dir=$(mktemp -d "$root/.context/tmp/broadcaster-profile.XXXXXX")
trap 'rm -rf "$dir"' EXIT
mkdir -p "$dir/.adder"
cp -R src "$dir/"
cp -R .adder/out "$dir/.adder/"
cat Adder.toml .adder/profile.toml > "$dir/Adder.toml"
cd "$dir"
"$root/target/release/adder" profile
