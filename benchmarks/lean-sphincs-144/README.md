# leanSPHINCS-144 signatures

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

This variant uses 18-byte nodes. For 20-byte nodes, see
[leanSPHINCS-160](../lean-sphincs-160/README.md).

The verified **21,704-byte** runtime spends **70,671 gas** on `key0_0`
and **70,658 gas** on `kat`. On `key0_0` that is 13.6% below the official
Solidity verifier (81,822 gas) and 10 gas below ZeroDev (70,681 gas).
All 36 endpoint switches use 16-byte strides.

The SHA-256 of the decoded runtime is
`98b57474fbd7b840ce79880c543680320f7aaaaec9b1f8451d2b82724d7edd5a`.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/lean-sphincs-144
adder check
adder test
adder build -j 2
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
```

[Forge](test/Sphincs.t.sol) checks the two valid signatures, a changed
message and short input. Read the named execution logs for the two valid
signatures. Verification and fresh replay of the 220 proof modules can
each take many minutes.

An earlier runtime matched 696/696 outcomes including 12 reverts. Across
that mixed corpus, Adder averaged 72,577 gas versus 59,409 for official
Solidity. That comparison has not been rerun for this runtime. It requires
external inputs beyond the checked-in tests.
