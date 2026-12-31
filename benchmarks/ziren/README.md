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

## Previous stateless Osaka results

These measurements use **one valid CompactShrink proof**. Raw and Mode 3
encode that same proof. The optimizer used the raw call for layout selection
at 10,000 runs. The table shows raw / Mode 3, including ZeroRuns in Tarn's
Mode 3 totals. The satellite count excludes the wrapper.

| Implementation | Execution gas | Deploy gas | Runtime bytes | Satellites |
|---|---:|---:|---:|---:|
| OPSuccinct | 10,580,055 / 10,790,610 | 144,547,894 / 144,547,894 | 658,679 / 658,679 | 48 |
| **Tarn** | **9,482,853 / 9,785,984** | **10,633,690 / 10,901,830** | **48,690 / 49,675** | **2** |

The verifier uses `tarn_do` with literal loop bounds and named
[workspace layouts](src/Params.lean).
The compiler discovers frame boundaries and prices the linked contracts
with the CompactShrink profile in the [manifest](Tarn.toml).

Compared with the [previous single-satellite measurement](https://github.com/sm-stack/tarn/blob/5dc8aa9/benchmarks/ziren/osaka.json),
the two-satellite bundle adds 1,644 runtime bytes and 408,394 deployment gas
and saves 25,315 execution gas in either encoding. The raw profile shows nine
satellite calls, up from eight, and 4,542 more gas in the Copies category.

Against OPSuccinct, Tarn saves 1,097,202 gas (10.37%) raw and 1,004,626 gas (9.31%)
in Mode 3. Including base and calldata charges, the Anvil receipts show
**12,678,077 gas raw** and **12,642,204 gas in Mode 3**. Both fit under
the Osaka cap.

| Contract | Runtime bytes | Deploy gas | Runtime SHA-256 |
|---|---:|---:|---|
| Main | 22,124 | 4,829,456 | `6b419c75c7259c23aabec7d6c7e6bed05d2d60c6b6e2ad48604e1109e4d1d84c` |
| sat_0 | 9,858 | 2,154,669 | `f2b2af06a7ebc6b2472da48b6112fff15cc9d2e527af49bd0022007ca13b76b8` |
| sat_1 | 16,708 | 3,649,565 | `bc1073ea37dbd807a75a5e61532bad2a6a4ed891dd90a1f6ab77f27887ab2540` |
| ZeroRuns | 985 | 268,140 | `921b3907741a6153f77f945330699c6f0c8db3971f35a52a480b86339a160d1d` |

All five Forge tests passed. The named gas logs matched the Anvil and
revm measurements. The Rust harness confirmed 16 raw and eight compressed
rejections. Native Lean replay also passed the parity and mutation checks.

None of the 24 rejected calls costs more than in the build before, which
expanded no frame. Execution gas by revm, for the bytes before and after:

| Rejected call | Before | After | Change |
|---|---:|---:|---:|
| Raw, one bit of `whir`, `path` or `last_path` | 9,542,002 | 9,482,839 | −59,163 |
| Raw, `reduction` | 6,019,358 | 5,977,219 | −42,139 |
| Raw, `last_root` | 4,224,597 | 4,182,458 | −42,139 |
| Raw, `opening` | 4,224,585 | 4,182,446 | −42,139 |
| Raw, `gkr` | 2,335,049 | 2,309,359 | −25,690 |
| Mode 3, `last_root` | 4,527,434 | 4,485,295 | −42,139 |
| Raw, `fraction` | 506,716 | 506,716 | 0 |
| Raw, `digest` or `public_output` | 189,323 | 189,323 | 0 |
| Raw, `noncanonical_field` | 183,326 | 183,326 | 0 |
| Raw, `profile`, `header` or `mode`, `truncated`, `selector` | 206, 180, 148, 74 | 206, 180, 148, 74 | 0 |
| Mode 3, `digest`, `profile`, `header`, `run` | 492,160, 303,043, 303,017, 102,576 | the same | 0 |
| Mode 3, `mode`, `truncated`, `selector` | 400, 265, 63 | the same | 0 |

Verification and `leanchecker --fresh AuditReplay` passed for **256 proof
modules** with only `[propext, Quot.sound]`. The audit checked both satellite pins
and both tamper tests. The audited theorem statement has SHA-256
`09c777b96cd3755974e45c76fc6e7846f97397561422f9596b70c80754991ae9`.

The constructor checks each satellite code hash with `EXTCODEHASH`.
The [Forge test](test/Ziren.t.sol) substitutes each satellite in turn
and checks that deployment fails.

| Check | Wall time (s) |
|---|---:|
| `tarn test` | 87.61 |
| `tarn build --no-verify --opt-jobs 2` | 530 |
| `tarn audit --summary` | 39.77 |
| `tarn build --proof-only -j 1` | 680 |
| `tarn audit -j 1` | 429 |
| `tarn test --profile` | 0.13 |
| `forge test -j 2 -vv` | 0.89 |
| Anvil measurement | 1.98 |
| `lake exe replay` | 33.47 |

Each command ran once on an Apple M4 Pro with 24 GiB RAM, Lean v4.36.0
and the prebuilt compiler and library. Audit reused the generated files
and replayed the import closure from scratch.
The build, the proof and the audit ran beside other work, with peaks of 3,750,
2,157 and 3,455 MB. The build took 179 s while the manifest kept every frame,
for 59,163 more execution gas.

The nightly command below, `tarn build --strict-trials -j 2 --opt-jobs 2`, ran three
times from scratch. No trial of the 49 was skipped or failed, and the bytes were
the same each time. The peak is of all processes together, 508 to 544 s into the
run, and one `lean` makes most of it:

| Run | Wall time (s) | Peak (MB) | `lean` | `tarn` | `lake` |
|---|---:|---:|---:|---:|---:|
| 1 | 1,187 | 3,611 | 3,023 | 528 | 60 |
| 2 | 1,109 | 3,348 | 3,089 | 208 | 51 |
| 3 | 1,116 | 3,803 | 3,128 | 615 | 60 |

## Reproduce

Use the repository Lean toolchain, release binaries,
Foundry 1.7.1 and solc 0.8.30. Run from the repository root.

```sh
export ELAN_TOOLCHAIN="$(cat formal/lean-toolchain)"
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/ziren
tarn build
tarn audit --summary
tarn audit
forge test -j 2 -vv
cargo run --release -p bench -- ziren-measure > .tarn/osaka.json
```

The measurement checks both ABI hashes and copies the raw call to
`.tarn/raw.abi`. For an additional independent replay, run `lake exe replay`
after measurement. The native Lean executable imports Main directly.
Run `cargo run --release -p bench -- check-integrity ziren` to check the bundle.
Verification, audit and the 24 EVM mutation checks use the release bundle
in `out`. Forge deploys the generated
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
  padded calldata whose size plus the largest forwarded prefix is below
  2²⁵⁶, given the required satellite and ROM code. Protocol soundness,
  transport decoding, deployment and physical gas bounds are outside that
  statement.
