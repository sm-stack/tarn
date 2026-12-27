# Airbender and ArkLib

[Execution theorem](Bridge.lean) · [Theorems and axiom reports](Verification.md) · [Raw verifier](../src/Main.lean)

This Lean 4.36.0 project pins [Verified-zkEVM/ArkLib at 08dd9464](https://github.com/Verified-zkEVM/ArkLib/tree/08dd9464aa25b80202f3877103676d59f24aa013/ArkLib/ProofSystem).
It imports Airbender through Tarn's generated contract package. ArkLib and
Mathlib stay outside the compiler build.

## From bytecode to claim batching

`AirBridge.bytecode_with_arklib_batch` proves that, given the satellite
code pin, running `Verified.code` produces the outcome of the raw verifier
with its handoff loop expressed using `Whir.LinearClaim.combine`. The proof
uses `Verified.stock`, `entry_eq` and `handoff_eq`. The latter replaces
the loop in [Fold](../src/Fold.lean) while preserving gamma writes,
the surrounding transcript, the work check and cap reads.

[Batch](Batch.lean) follows all 14 column reads in order, including
interpolation after each gamma write. The coefficient at index i is
`r^i` in the field. Each product is below p, so delaying reduction of the
sum until after the loop cannot overflow 256 bits. `handoff_combine`
identifies the result with the combined claim value for **any** family of
ArkLib weights. `handoff_holds` requires each claim to hold for the same
message. `handoff_error` gives the exact weighted error identity. The
execution theorem uses only the combined value. It does not construct a
valid opening or derive the weights from circuit semantics.

## Field, folding and sumcheck

* [Prime](Prime.lean) checks a Lucas certificate with generator 3 for
  `Airbender.p = 0x7000000000000000000000000000001 = 7 * 2^120 + 1`.
  [Arithmetic](Arithmetic.lean) supplies `Fact p.Prime` and establishes
  the casts of `reduce` and `mul` to `ZMod p`. It proves the word bounds
  used for interpolation, equality factors and round evaluation.
* [Scalar](Scalar.lean) identifies interpolation with the actual
  `Whir.FoldingRound.scalar` message fold at every pair of canonical
  endpoints. Its field value is `(1 - r) * a + r * b`. The theorem
  `scalar_security` instantiates ArkLib's bundled security properties
  for a supplied product encoding. The bridge checks the dependencies of
  `scalar_complete`, `scalar_claimSoundness` and `scalar_mcaBound`.
* [Round](Round.lean) identifies the two transmitted coefficients in
  [Gkr](../src/Gkr.lean) with ArkLib's degree-two Gruen codec. For a
  canonical claim v and coefficients b and c, the missing constant is
  `v - z * (b + c)` in the field. [Factored](Factored.lean) proves the
  successful sum check and the next claim at r for the corresponding
  `eqFactored.roundWith` step. `eqFactor` matches both a one-coordinate
  WHIR equality kernel and interpolation of the two sumcheck weights
  when its first argument is canonical.

## Scope

ArkLib proves mathematical protocol results under its own hypotheses.
The checked sumcheck and zero-check round-by-round soundness theorems
are referenced separately. The bridge does not prove that all executions
satisfy their challenge or oracle assumptions. The Keccak Fiat-Shamir
transcript, Merkle cap wire format and RISC-V circuit wiring remain at
the Airbender spec layer. Full protocol soundness and equivalence to
the published verifier remain open. The Solidity adapter and registry
are outside the raw bytecode theorem.

## Reproduce

Run from the Tarn repository root with Rust and elan installed.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make build
make lean
export PATH="$PWD/target/release:$PATH"
cd benchmarks/airbender
tarn build --strict-trials -j 2 --opt-jobs 2
tarn audit -j 2
cd bridge
lake exe cache get
lake build
lake env leanchecker Bridge
```

Lake and one `lean` together take more than 4.3 GB of resident memory here.
Build the contract before invoking Lake in this directory. The manifest
uses `../.tarn` for the generated `Statements` module, proof parts and
Airbender source imports. The guards in [Bridge](Bridge.lean) check the
axiom reports during the build. The compiler theorem uses only
`[propext, Quot.sound]`. The mathematical bridge also uses `Classical.choice`.
