# Ziren CompactShrink

[Lean source](src/Main.lean) · [Manifest](Adder.toml) · [All benchmarks](../README.md)

The verifier implements `verify(bytes,bytes32)` for the fixed
[ZKET profile](src/Params.lean). It returns one word equal to 1 on success
and reverts on failure. The first argument is a raw packet. The second is
the public output digest. The verifier checks the wire format and field
elements, binds the digest with Poseidon2, checks the GKR layers, evaluates
the AIR and jagged PCS claims, and verifies the WHIR openings. The field is
KoalaBear with quartic extension X⁴ − 3.

The [Wave 5b-opt report](../../docs/reports/ziren-wave5b.md) compares execution
and deployment with Wave 5b, c-8, the manual f-2c verifier and OPSuccinct. [osaka.json](osaka.json)
contains per-opcode counts and gas, runtime hashes, route counts and mutation
names. Historical records include [c-7](baselines/osaka-c7.json),
[the original c-7 comparison](baselines/osaka-z2.json) and
[c-8 with OPSuccinct](baselines/osaka-c8.json).

## Osaka results

Values are raw / Mode 3. The Adder Mode 3 totals include ZeroRuns. The
satellite column counts only the Adder satellites or OPSuccinct auxiliaries.

| Version | Execution gas | Deploy gas | Runtime bytes | Satellites |
|---|---:|---:|---:|---:|
| c-7 original | 11,598,892 / 11,942,482 | 11,175,925 / 11,462,798 | 51,183 / 52,255 | 2 |
| c-8 | 11,420,977 / 11,764,567 | 12,532,344 / 12,819,217 | 57,489 / 58,561 | 2 |
| OPSuccinct | 10,580,055 / 10,790,610 | 144,547,894 / 144,547,894 | 658,679 / 658,679 | 48 |
| Wave 5b | 12,249,773 / 12,593,363 | 10,319,768 / 10,606,629 | 47,409 / 48,481 | 1 |
| **Wave 5b-opt** | **9,994,005 / 10,297,136** | **10,248,344 / 10,516,484** | **46,872 / 47,857** | **2** |

The [automatically split bundle](../../docs/reports/ziren-wave5b.md#deployed-code)
uses Main and two satellites. OPSuccinct costs 14.10× as much to deploy
for raw calls. Adder saves **586,050 gas (5.54%) raw** and **493,474 gas
(4.57%) in Mode 3** per proof. Raw execution fell 2,255,768 gas from
Wave 5b. At 13,189,229 and 13,153,356 gas including base and calldata,
both transactions fit under the Osaka cap.

The [report](../../docs/reports/ziren-wave5b.md#where-the-gas-went)
breaks down the profile, [proof generation fixes](../../docs/reports/ziren-wave5b.md#proof-generation)
and [fresh kernel replay](../../docs/reports/ziren-wave5b.md#verification-and-timing).
The manifest uses 10,000 optimizer runs. The winning layout uses a beam
of six, four moves and 32 spill places. The same valid fixture drives
selection and measurement.

Fresh kernel replay passed for 55 proof modules with only
`[propext, Quot.sound]`. Main’s runtime SHA-256 is
`9a64afed9154ba7ea9c28fb13d211001a950961fa9942cc323e1c256e4f73cd5`.
The [runtime table](../../docs/reports/ziren-wave5b.md#deployed-code)
lists both satellite hashes, constructor pins and the wrapper hash.

## Reproduce

Use the repository Lean toolchain, release binaries, Python 3.11 or later,
Foundry 1.7.1 and solc 0.8.30. Run from the repository root.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
cargo build --release -p adder -p evmrun
export PATH="$PWD/target/release:$PATH"
cd benchmarks/ziren
adder test
adder build -j 2
adder profile
python3 measure.py --fixtures
lake exe replay
adder verify -j 2
adder audit -j 2
python3 tamper.py
forge test -vv --gas-report
python3 measure.py > .adder/osaka.json
```

The two manifest tests use the fast layout in `.adder/test`. The native
Lean executable imports Main directly and reads the raw call extracted
by `measure.py --fixtures`. Verification, audit and the 24 EVM mutation
checks use the release bundle in `.adder/out`. Forge deploys the generated
creation code via the deterministic deployer and checks every Adder runtime.
The separate Mode 3 wrapper expands the packet and calls Main.
Use the named gas logs for this fixture. Forge's test totals include file
parsing, fixture checks and repeated calls. The Python harness starts its
own local Osaka Anvil, checks the exact forwarded bytes and reconciles
transaction receipts with the release revm opcode trace.

## Inputs and coverage

- [Adder.toml](Adder.toml) holds the real 206,852-byte ABI call as selector
  and words, plus a missing-packet rejection. The 206,726-byte packet has
  SHA-256 `3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa`.
- [mode3.abi](test/mode3.abi) is the 181,636-byte call made with
  `encode_zero_runs(packet, 20992, 3835, 8)` from
  [OPSuccinct](https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9/contracts/ziren-shrink-verifier).
  The MIT [dictionary decoder](test/HashDictionaryWire.sol) adapts that
  revision to track the output cursor directly. Both ABI hashes are pinned
  in Forge and Python.
- [Replay.lean](Replay.lean) independently decodes Mode 3 and checks the
  two encodings and 16 raw plus eight compressed mutations. [Parity.lean](Parity.lean)
  checks paired byte reversal, chip transcript serialization, field products,
  tensor sums, WHIR rows and monomial evaluations against simpler computations.
- The Lean theorem relates the deployed raw runtime to the source for
  every modeled call with the required satellite code. Protocol soundness,
  transport decoding, deployment and physical gas bounds are outside that
  statement.
