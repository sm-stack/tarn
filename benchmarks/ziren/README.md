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
| Before source simplification | 9,838,314 / 10,141,445 | 10,570,640 / 10,838,780 | 48,385 / 49,370 | 2 |
| **Current** | **9,734,019 / 10,037,150** | **10,408,426 / 10,676,566** | **47,639 / 48,624** | **2** |

The verifier now uses literal loop bounds and named [workspace layouts](src/Params.lean).
The [manifest](Adder.toml) selects which functions share a frame. Hot loops
use small arithmetic operations directly. Compared with the previous
build, both paths save **104,295 execution gas**, 162,214 deployment gas
and 746 runtime bytes.

Against OPSuccinct, Adder saves 846,036 gas (8.00%) raw and 753,460 gas (6.98%)
in Mode 3. Including base and calldata charges, the Anvil receipts show
**12,929,243 gas raw** and **12,893,370 gas in Mode 3**. Both fit under
the Osaka cap.

| Contract | Runtime bytes | Deploy gas | Runtime SHA-256 |
|---|---:|---:|---|
| Main | 21,080 | 4,605,750 | `28aa7c19eb7253488cacc0b01aaa1686821b4c13d8a2604ce8e3053566fad115` |
| sat_0 | 9,835 | 2,149,679 | `c84ac2d8fde03e206b31ba322fe18dcdd10f312c9e8269a78c223d5450b5d34f` |
| sat_1 | 16,724 | 3,652,997 | `b089c933c7d1f5feb2c875c47e3348cb535266e756435842c2d8d4ad8718fe2c` |
| ZeroRuns | 985 | 268,140 | `b9856e1d3e4c3528a049e238a0f7052ab7386bb5fea6882248dea0b65ce76f7f` |

All five Forge tests passed. The named gas logs matched the Anvil and
revm measurements. The Rust harness confirmed 16 raw and eight compressed
rejections. Native Lean replay also passed the parity and mutation checks.

Verification and `leanchecker --fresh AuditReplay` passed for **286 proof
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
  The [MIT-licensed](LICENSE-OPSUCCINCT) [dictionary decoder](test/HashDictionaryWire.sol) adapts that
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
