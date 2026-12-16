# leanSPHINCS-144 signatures

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

This variant uses 18-byte nodes. For 20-byte nodes, see
[leanSPHINCS-160](../lean-sphincs-160/README.md).

On the valid `key0_0` signature, Adder spends **71,160 gas** in
**22,675 bytes**, 13.0% below the official Solidity verifier at 81,822.
ZeroDev uses 70,681 gas. The second valid signature costs Adder 71,147.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/lean-sphincs-144
adder check
adder build -j 2
adder verify -j 2
adder audit -j 2
forge test -vv --gas-report
```

[Forge](test/Sphincs.t.sol) checks the two valid signatures, a changed
message and short input. Read the named execution logs. Verification and
fresh replay of the 140 proof modules can each take many minutes.

The recorded comparison matched
696/696 outcomes including 12 reverts. Across that mixed corpus, Adder
averaged 72,577 gas versus 59,409 for official Solidity. The full corpus
requires external inputs beyond the checked-in tests.
