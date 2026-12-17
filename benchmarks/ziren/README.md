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
| Before `adder_do` | 9,734,019 / 10,037,150 | 10,408,426 / 10,676,566 | 47,639 / 48,624 | 2 |
| **Current** | **9,508,168 / 9,811,299** | **10,225,296 / 10,493,436** | **47,046 / 48,031** | **1** |

All 22 source files enable `adder.coreOnly`. The verifier uses `adder_do`
with literal loop bounds and named [workspace layouts](src/Params.lean).
The [manifest](Adder.toml) selects which functions share a frame.
The strict build accepted all 18 trials. The selected bundle uses one fewer
satellite, saves 225,851 raw gas and reduces runtime size by 593 bytes.

Against OPSuccinct, Adder saves 1,071,887 gas (10.13%) raw and 979,311 gas (9.08%)
in Mode 3. Including base and calldata charges, the Anvil receipts show
**12,703,392 gas raw** and **12,667,519 gas in Mode 3**. Both fit under
the Osaka cap.

| Contract | Runtime bytes | Deploy gas | Runtime SHA-256 |
|---|---:|---:|---|
| Main | 24,220 | 5,276,873 | `5bad6bab25864ad9014f69d175f263b53d931b9be49c5b878f6c4db8dee4408f` |
| sat_0 | 22,826 | 4,948,423 | `7d08b02787cd457e655750792139f3a0b09a0d57d02732542958967674e79335` |
| ZeroRuns | 985 | 268,140 | `a3429b29df7e5af681a016ffdb8dc0f3a860255d83dd8b0173bb4e1ed328c897` |

All five Forge tests passed. The named gas logs matched the Anvil and
revm measurements. The Rust harness confirmed 16 raw and eight compressed
rejections. Native Lean replay also passed the parity and mutation checks.

Verification and `leanchecker --fresh AuditReplay` passed for **261 proof
modules** with only `[propext, Quot.sound]`. The audit checked the satellite pin
and both tamper tests. The audited theorem statement has SHA-256
`ddcc9d2582a137a07d8483012912710135372a5de2c819ef4186bd386ab00578`.

The constructor checks the satellite code hash with `EXTCODEHASH`.
The [Forge test](test/Ziren.t.sol) substitutes the satellite
and checks that deployment fails.

## Reproduce

Use the repository Lean toolchain, release binaries,
Foundry 1.7.1 and solc 0.8.30. Run from the repository root.

```sh
export ELAN_TOOLCHAIN="$(cat formal/lean-toolchain)"
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/ziren
adder test
adder build --strict-trials -j 1 --opt-jobs 1
adder inspect
adder verify -j 1
adder audit -j 1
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
