# Ziren CompactShrink

[Lean source](src/Main.lean) · [Manifest](Tarn.toml) · [All benchmarks](../README.md)

The verifier implements `verify(bytes,bytes32)` for the fixed
[ZKET profile](src/Params.lean). It returns one word equal to 1 on success
and reverts on failure. The first argument is a raw packet. The second is
the public output digest. The verifier checks the wire format and field
elements, binds the digest with Poseidon2, checks the GKR layers, evaluates
the AIR and jagged PCS claims, and verifies the WHIR openings. The field is
KoalaBear with quartic extension X⁴ − 3.

[osaka.json](osaka.json) contains per-opcode counts and gas, runtime hashes,
route counts and mutation names.

## Osaka results

These measurements use **one valid CompactShrink proof**. Raw and Mode 3
encode that same proof. The optimizer used the raw call for layout selection
at 10,000 runs. The table shows raw / Mode 3, including ZeroRuns in Tarn's
Mode 3 totals. The satellite count excludes the wrapper.

| Implementation | Execution gas | Deploy gas | Runtime bytes | Satellites |
|---|---:|---:|---:|---:|
| OPSuccinct | 10,580,055 / 10,790,610 | 144,547,894 / 144,547,894 | 658,679 / 658,679 | 48 |
| **Tarn** | **9,542,016 / 9,845,147** | **10,536,722 / 10,804,862** | **48,233 / 49,218** | **2** |

The verifier uses `tarn_do` with literal loop bounds and named
[workspace layouts](src/Params.lean).
The [manifest](Tarn.toml) selects which functions share a frame.
The strict build accepted all 17 trials.

Compared with the [previous single-satellite measurement](https://github.com/sm-stack/tarn/blob/5dc8aa9/benchmarks/ziren/osaka.json),
the two-satellite bundle adds 1,187 runtime bytes, 311,426 deployment gas
and 33,848 execution gas in either encoding. The raw profile shows nine
satellite calls, up from eight, and 30,225 more gas in the Copies category.

Against OPSuccinct, Tarn saves 1,038,039 gas (9.81%) raw and 945,463 gas (8.76%)
in Mode 3. Including base and calldata charges, the Anvil receipts show
**12,737,240 gas raw** and **12,701,367 gas in Mode 3**. Both fit under
the Osaka cap.

| Contract | Runtime bytes | Deploy gas | Runtime SHA-256 |
|---|---:|---:|---|
| Main | 21,667 | 4,732,488 | `9b6fce513e75ae96e7642c55dffca09f2a2804232ac6bd5cd1ce847d5be695e3` |
| sat_0 | 9,858 | 2,154,669 | `f5c9f580ba7b89193240235b8c98c93ae1fda169b4837b230ee68230a70add3e` |
| sat_1 | 16,708 | 3,649,565 | `bc1073ea37dbd807a75a5e61532bad2a6a4ed891dd90a1f6ab77f27887ab2540` |
| ZeroRuns | 985 | 268,140 | `2d4ba7631a677041830ba003231845583a7269cef658f542d45d5f0820cc2449` |

All five Forge tests passed. The named gas logs matched the Anvil and
revm measurements. The Rust harness confirmed 16 raw and eight compressed
rejections. Native Lean replay also passed the parity and mutation checks.

Verification and `leanchecker --fresh AuditReplay` passed for **257 proof
modules** with only `[propext, Quot.sound]`. The audit checked both satellite pins
and both tamper tests. The audited theorem statement has SHA-256
`9d8d4712026660f035a5fa0046932d60af5d26f67b92f6c86a36f10de92e7b9e`.

The constructor checks each satellite code hash with `EXTCODEHASH`.
The [Forge test](test/Ziren.t.sol) substitutes each satellite in turn
and checks that deployment fails.

| Check | Wall time (s) |
|---|---:|
| `tarn test` | 87.61 |
| `tarn build --no-verify --strict-trials -j 2 --opt-jobs 2` | 264.67 |
| `tarn audit --summary` | 39.77 |
| `tarn build --proof-only -j 2` | 547.32 |
| `tarn audit -j 2` | 390.30 |
| `tarn test --profile` | 0.13 |
| `forge test -j 2 -vv` | 0.89 |
| Anvil measurement | 1.98 |
| `lake exe replay` | 33.47 |

Each command ran once on an Apple M4 Pro with 24 GiB RAM, Lean v4.36.0
and the prebuilt compiler and library. Audit reused the generated files
and replayed the import closure from scratch.

## Reproduce

Use the repository Lean toolchain, release binaries,
Foundry 1.7.1 and solc 0.8.30. Run from the repository root.

```sh
export ELAN_TOOLCHAIN="$(cat formal/lean-toolchain)"
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/ziren
tarn test
tarn build --strict-trials -j 2 --opt-jobs 2
tarn audit --summary
tarn audit -j 2
tarn test --profile
forge test -j 2 -vv
cargo run --release -p bench -- ziren-measure > .tarn/osaka.json
```

The measurement checks both ABI hashes and copies the raw call to
`.tarn/raw.abi`. For an additional independent replay, run `lake exe replay`
after measurement. The native Lean executable imports Main directly.
Run `cargo run --release -p bench -- check-integrity ziren` to check the bundle.
Verification, audit and the 24 EVM mutation checks use the release bundle
in `.tarn/out`. Forge deploys the generated
creation code via the deterministic deployer and checks every Tarn runtime.
The separate Mode 3 wrapper expands the packet and calls Main.
Use the named gas logs for this fixture. Forge's test totals include file
parsing, fixture checks and repeated calls. The Rust harness starts its
own local Osaka Anvil, checks the exact forwarded bytes and reconciles
transaction receipts with the release revm opcode trace.

## Inputs and coverage

- [Tarn.toml](Tarn.toml) profiles the [206,852-byte ABI call](fixtures/compact-shrink.bin)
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
