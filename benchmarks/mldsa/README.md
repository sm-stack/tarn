# ML-DSA-44 against Fireblocks

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verified kernel occupies **19,398 bytes** in one contract. The seed
call costs **1,138,659 gas** vs Fireblocks at 1,222,945. Adder costs less
on all 100 known-answer calls, totaling 159,975,820 vs 172,581,722 gas.

## Reproduce

The measured build inlines `commitment`. Requesting a separate frame
for it caused high memory use during export. The following commands
use a temporary copy with that frame disabled. The exported graph
matched the previous inlined build byte for byte.

Run from the repository root with Rust, elan and Foundry installed.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
work=$(mktemp -d)
(cd benchmarks/mldsa && cp -R src test fireblocks foundry.toml AdderVerifier.sol "$work/")
sed -e "s|^adder_path = .*|adder_path = \"$PWD\"|" -e 's/^frames = .*/frames = []/' \
  benchmarks/mldsa/Adder.toml > "$work/Adder.toml"
cd "$work"
adder test
adder build -j 2 --opt-jobs 2
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
```

Keep `--gas-report` for the reported account costs. The [Forge suite](test/MlDsa.t.sol)
uses [checked-in vectors](test/vectors/) and the [Fireblocks implementation](fireblocks/).
It covers pure mode with an empty context, including malformed signatures.

Gas includes the [483-byte Solidity adapter](AdderVerifier.sol). Only the
kernel has a compilation proof. Both implementations require an authenticated
20,545-byte prepared key contract. Measurements exclude registration, key
preparation and deployment.
