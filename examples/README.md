# Adder examples

Start with [a sum over calldata](highlevel/src/Main.lean). It folds a Solidity
`uint256[]` into one word. The [manifest](highlevel/Adder.toml) checks a
three-element sum and a malformed offset that must revert.

From the repository root, with Rust and [elan](https://github.com/leanprover/elan) installed, run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build lean
export PATH="$PWD/target/release:$PATH"
cd examples/highlevel
adder test
adder build
adder verify
adder audit
```

## Choose an example

| Example | What to look for | How to run it from the root after setup |
| --- | --- | --- |
| [High-level contracts](highlevel/) | Typed calldata, folds and ABI generation | `(cd examples/highlevel && adder test)` |
| [CLZ](clz/src/Main.lean) | Bit length including the zero case | `(cd examples/clz && adder test)` |
| [ROM](rom/src/Main.lean) | A constant table in a separate runtime | `(cd examples/rom && adder test)` |
| [Math](math/) | Full-width multiplication and division, logarithms and rounding | `make -C examples/math check` |
| [Calldata](calldata/) | Checked array decoding and polynomial evaluation | `make -C examples/calldata check` |
| [Merkle](merkle/) | A variable-depth Keccak path | `make -C examples/merkle check` |
| [Exp64](exp64/) | Fixed-point exponentiation and Solidity integration | `make -C examples/exp64 check` |

The last four examples use dedicated Lake packages and Makefiles.
Install [Foundry](https://getfoundry.sh/) for Solidity comparisons.
See the [worked example guide](../docs/starting-an-example.md) for their structure.

## More high-level contracts

Each subdirectory has its own `Adder.toml`. Run the same Adder commands there.

- [Merkle path](highlevel/merklePath/src/Main.lean) orders each pair before hashing.
- [Array combinators](highlevel/combinators/src/Main.lean) compose array operations.
- [Packed inputs](highlevel/baby/src/Main.lean) read coefficients from calldata.
- [Refinement](highlevel/refinement/src/Main.lean) gives the optimizer a proved alternative.

For larger programs, see the [six verifier benchmarks](../benchmarks/README.md).

## Third-party source credits

- The [Merkle baselines](merkle/baseline/src/) include Solady’s
  `MerkleProofLib.sol` and OpenZeppelin Contracts’ `MerkleProof.sol` and
  `Hashes.sol`, all under MIT.
- The [fixed-point contracts](exp64/baseline/src/) include yieldspace-tv’s
  `Exp64x64.sol` and `Math64x64.sol` at `850faa47` (GPL-3.0-or-later).
- The [GF(2¹²⁸) products](math/baseline/gf128-vectors.txt) come from
  leanVM’s tests at `93a082ff` (MIT or Apache-2.0).
- The [hash suite](../tests/hash/baseline/src/Pieces.sol) includes statements
  from Nicolas Consigny’s leanSPHINCS verifier ([MIT](../tests/hash/baseline/LICENSE-leanSPHINCS)).
