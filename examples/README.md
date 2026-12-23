# Tarn examples

Start with [a sum over calldata](highlevel/src/Main.lean). The `@[external]`
entry folds a Solidity `uint256[]` into one word. Its [manifest](highlevel/Tarn.toml)
calls `sum` by name and checks both a three-element sum and a malformed offset.

From the repository root with Rust and [elan](https://github.com/leanprover/elan)
installed, build the pinned Lean library and put the release CLI on your path.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
(cd formal && lake build)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
(cd examples/highlevel && tarn test)
```

## Choose an example

| Project | What to look for |
| --- | --- |
| [High-level contracts](highlevel/src/Main.lean) | Typed calldata, folds and ABI generation |
| [CLZ](clz/src/Main.lean) | A proof that counting leading zeros agrees with binary search, including at zero |
| [ROM](rom/src/Main.lean) | Checked indices and modular products with a constant table in a separate runtime |
| [Vault](vault/README.md) | A stateful contract: storage, events, calls of an ERC-20 token, proofs about reentrancy and share prices, and Foundry tests |
| [SWAR](swar/README.md) | Scalar and packed arithmetic for BabyBear, Falcon and binary fields |

The vault is the end of the
[stateful tutorial](../docs/user-guide.md#tutorial-your-first-stateful-contract)
and has commands of its own. For the others, run `tarn test` in any directory
containing a `Tarn.toml` to compile the
fast layout and run the example cases in revm. Run `tarn build` there for
the optimized runtime in `.tarn/out/`.

## More high-level contracts

Each of these projects has its own manifest. For example, run
`(cd examples/highlevel/merklePath && tarn test)` from the root.

- [Merkle path](highlevel/merklePath/src/Main.lean) orders each pair before hashing.
- [Array combinators](highlevel/combinators/src/Main.lean) compose array operations.
- [Packed inputs](highlevel/baby/src/Main.lean) read coefficients from calldata.
- [Refinement](highlevel/refinement/src/Main.lean) gives the optimizer a proved alternative.

For complete applications, see the [verifier benchmarks](../benchmarks/README.md).
