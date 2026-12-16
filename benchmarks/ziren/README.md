# Ziren CompactShrink

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verifier implements `verify(bytes,bytes32)` for the fixed
[ZKET profile](src/Params.lean). It returns one word equal to 1 on success
and reverts on failure. The first argument is a raw packet. The second is
the public output digest. The verifier checks the wire format and field
elements, binds the digest with Poseidon2, checks the GKR layers, evaluates
the AIR and jagged PCS claims, and verifies the WHIR openings. The field is
KoalaBear with quartic extension X⁴ − 3.

[osaka.json](osaka.json) contains per-opcode counts and gas, runtime hashes,
route counts and mutation names. Historical records include the
[original baseline](baselines/osaka-c7.json), a
[source comparison](baselines/osaka-z2.json) and the
[revised baseline alongside OPSuccinct](baselines/osaka-c8.json).

## Osaka results

These measurements use **one valid CompactShrink proof**. Raw and Mode 3
encode that same proof. The optimizer used the raw call for layout selection
at 10,000 runs. The table shows raw / Mode 3, including ZeroRuns in Adder's
Mode 3 totals. The satellite count excludes the wrapper.

| Version | Execution gas | Deploy gas | Runtime bytes | Satellites |
|---|---:|---:|---:|---:|
| Original baseline | 11,598,892 / 11,942,482 | 11,175,925 / 11,462,798 | 51,183 / 52,255 | 2 |
| Revised baseline | 11,420,977 / 11,764,567 | 12,532,344 / 12,819,217 | 57,489 / 58,561 | 2 |
| OPSuccinct | 10,580,055 / 10,790,610 | 144,547,894 / 144,547,894 | 658,679 / 658,679 | 48 |
| Initial Surface port | 12,249,773 / 12,593,363 | 10,319,768 / 10,606,629 | 47,409 / 48,481 | 1 |
| Optimized Surface port | 9,994,005 / 10,297,136 | 10,248,344 / 10,516,484 | 46,872 / 47,857 | 2 |
| Before loop effect analysis | 9,839,824 / 10,142,955 | 10,572,164 / 10,840,304 | 48,392 / 49,377 | 2 |
| **Current** | **9,838,314 / 10,141,445** | **10,570,640 / 10,838,780** | **48,385 / 49,370** | **2** |

With loop effect analysis, [Chips.lean](src/Chips.lean) reads the first
opening inside `interaction`. Compared with the build before that change,
both paths save **1,510 execution gas**, 1,524 deployment gas and seven
runtime bytes.

Against OPSuccinct, Adder saves 741,741 gas (7.01%) raw and 649,165 gas
(6.02%) in Mode 3. Including base and calldata charges, the Anvil receipts show
**13,033,538 gas raw** and **12,997,665 gas in Mode 3**. Both fit under
the Osaka cap.

| Contract | Runtime bytes | Deploy gas | Runtime SHA-256 |
|---|---:|---:|---|
| Main | 21,477 | 4,692,485 | `eca22f2593c8c2a900e9a70cc09fef10f83a9d516797bb0f2961fb4332bbfa36` |
| sat_0 | 9,914 | 2,166,694 | `e972c36a13b438d0711d5a12fa2c20a7332ddb1c3c3704c306e60f0eefc09bf2` |
| sat_1 | 16,994 | 3,711,461 | `7e364464a4e586110d5977b913252b595c199ab576d98f4dafd1a275cbd1a0c7` |
| ZeroRuns | 985 | 268,140 | `c2bd700d867d4a3b8dba1b3f67390b86fe6018ddf7d712b867365cca771c9a11` |

All five Forge tests passed. The named gas logs matched the Anvil and
revm measurements. The Rust harness confirmed 16 raw and eight compressed
rejections.

Verification and `leanchecker --fresh AuditReplay` passed for **273 proof
modules** with only `[propext, Quot.sound]`. The audit checked both pins
and both tamper tests.
The constructor checks both satellite code hashes with `EXTCODEHASH`.
The [Forge test](test/Ziren.t.sol) substitutes each satellite in turn
and checks that deployment fails.

## Reproduce

Use the repository Lean toolchain, release binaries,
Foundry 1.7.1 and solc 0.8.30. Run from the repository root.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/ziren
adder test
adder build -j 2 --opt-jobs 2
adder inspect
adder verify -j 2
adder audit -j 2
forge test -vv
cargo run --release -p bench -- ziren-measure > .adder/osaka.json
```

The measurement checks both ABI hashes and copies the raw call to
`.adder/raw.abi`. For an additional independent replay, run `lake exe replay`
after measurement. The native Lean executable imports Main directly.
Run `cargo run --release -p bench -- check-integrity ziren` to check the bundle.
Verification, audit and the 24 EVM mutation checks use the release bundle
in `.adder/out`. Forge deploys the generated
creation code via the deterministic deployer and checks every Adder runtime.
The separate Mode 3 wrapper expands the packet and calls Main.
Use the named gas logs for this fixture. Forge's test totals include file
parsing, fixture checks and repeated calls. The Rust harness starts its
own local Osaka Anvil, checks the exact forwarded bytes and reconciles
transaction receipts with the release revm opcode trace.

## Inputs and coverage

- [Adder.toml](Adder.toml) profiles the [206,852-byte ABI call](fixtures/compact-shrink.bin)
  including its selector. Forge checks the missing-packet rejection.
  The 206,726-byte packet has
  SHA-256 `3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa`.
- [mode3.abi](test/mode3.abi) is the 181,636-byte call made with
  `encode_zero_runs(packet, 20992, 3835, 8)` from
  [OPSuccinct](https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9/contracts/ziren-shrink-verifier).
  The MIT [dictionary decoder](test/HashDictionaryWire.sol) adapts that
  revision to track the output cursor directly. Both ABI hashes are pinned
  in Forge and Rust.
- [Replay.lean](Replay.lean) independently decodes Mode 3 and checks the
  two encodings and 16 raw plus eight compressed mutations. [Parity.lean](Parity.lean)
  checks paired byte reversal, chip transcript serialization, field products,
  tensor sums, WHIR rows and monomial evaluations against simpler computations.
- The Lean theorem relates the deployed raw runtime to the source for
  every modeled call with the required satellite code. Protocol soundness,
  transport decoding, deployment and physical gas bounds are outside that
  statement.
