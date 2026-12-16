# leanSPHINCS-144 signatures

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

This variant uses 18-byte nodes. For 20-byte nodes, see
[leanSPHINCS-160](../lean-sphincs-160/README.md).

The verified **21,690-byte** runtime spends **70,642 gas** on `key0_0`
and **70,629 gas** on `kat`. On `key0_0` that is 13.7% below the official
Solidity verifier (81,822 gas) and 39 gas below ZeroDev (70,681 gas).
All 36 endpoint switches use 16-byte strides.

`adder inspect` expands the manifest entry `verify` and its helpers.
The bytecode theorem relates the runtime to `verify.asWords cd`.
Verification passed for **220 proof modules** with axioms
`[propext, Quot.sound]`. The audit matched every runtime byte to
`Verified.code` and passed both tamper checks and fresh kernel replay
(`leanchecker --fresh AuditReplay`).

The SHA-256 of the decoded runtime is
`1a4740bb3c311b067d78c37871fa5bb7f13efa73eb2d789a1a4e4ecf43b84b36`.

## Reproduce

From the repository root with Rust, elan and Foundry installed, run
the following commands.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
(cd formal && lake build Adder)
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/lean-sphincs-144
ADDER_OPT_DIAG=1 adder build -j 2
adder inspect
adder verify -j 2
adder audit -j 2
forge test -vv
```

[Forge](test/Sphincs.t.sol) passed all four tests. Both valid signatures
returned 1, the changed message returned 0 and short input reverted.
Compare the named `Verifier execution gas` logs with the optimizer's
`opt selected case` lines. The Forge test totals include the cost of
the test harness.

## Mixed inputs

On a separate corpus of valid and malformed calls, the 22,675-byte Adder
runtime matched the official Solidity verifier on 696/696 outcomes, including
12 reverts. Adder averaged 72,577 gas versus 59,409 for Solidity. These
results apply only to that runtime. The external corpus is outside the
checked-in tests for the 21,690-byte runtime.
