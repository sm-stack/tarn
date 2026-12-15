# Ziren CompactShrink as one Lean entry

> Commands using the old Ziren source directories require the [historical checkout](ziren-sources.md).

## Stage z-2

[Karatsuba and packed WHIR folding](ziren-parity-z2.md) raised execution
and transaction cost by **45,966 gas** versus c-7 on each transport.
Compute fell by 31,414 gas, while copies, memory and control together
rose by 77,380. The compiler and trusted core are unchanged from `2729dee`.

| Transport | Execution | Transaction | STATICCALLs | Contracts | Runtime bytes | Deploy gas | Gas below cap |
|---|---:|---:|---:|---:|---:|---:|---:|
| Raw | 11,644,858 | 14,840,082 | 9 | 3 | 51,891 | 11,330,684 | 1,937,134 |
| Mode 3 | 11,988,448 | 14,844,668 | 10 | 4 | 52,963 | 11,617,557 | 1,932,548 |

The [six-build Osaka comparison](../../benchmarks/ziren/baselines/osaka-z2.json) includes
both valid calls and all 24 rejected mutations for each monolith. Native
Lean returned `[1]` on the raw input. Mode 3 forwarded the identical
bytes through the separate decoder. The [differential checks (`Parity.lean`)](ziren-sources.md#monolith)
cover every real folding row, maximum values and seeded random inputs.

`adder verify` and `adder audit` passed with both satellite pins and
only `[propext, Quot.sound]`. Kernel replay covered `Planned`, all 219
generated modules and `Statements`. Both built-in and all 12 external
tamper checks passed. See [proof and replay](ziren-parity-z2.md#proof-and-replay).

## Stage c-7

[Hot scheduling and placement](multi-contract-c7.md) saved **680,743
execution gas** against c-6 on both transports. The winner expands 27
caller/callee pairs, schedules 16 hot frames and uses three runtimes.
Main is 23,367 bytes and its satellites are 9,004 and 18,812 bytes.
The [fresh Osaka measurements](../../benchmarks/ziren/baselines/osaka-c7.json) include
opcode totals for all five builds and 24 rejected mutations per Adder build.

| Transport | Execution | Transaction | STATICCALLs | Gas below cap |
|---|---:|---:|---:|---:|
| Raw | 11,598,892 | 14,794,116 | 9 | 1,983,100 |
| Mode 3 | 11,942,482 | 14,798,702 | 10 | 1,978,514 |

Both paths still cost more than OPSuccinct and f-2c. Copies alone cost
6,328,443 raw gas. Mode 3 adds a separate decoder outside the theorem.

`adder verify` and `adder audit` passed with both satellite code pins
and only `[propext, Quot.sound]`. Kernel replay covered `Planned`, 230
generated modules and `Statements`. All 12 external tamper checks passed.
See the [proof results and hashes](multi-contract-c7.md#proof-generation).

## Stage c-6

[Automatic placement](auto-inlining-c6.md) reduced raw execution by
**1,025,112 gas** on the unchanged verifier. Main has 23,266 bytes and
the satellite has 23,810 bytes. The two contracts cost 10,241,192 gas
to deploy, up 496,296. The optional 1,072-byte decoder adds 286,873.
The [fresh Osaka results](../../benchmarks/ziren/baselines/osaka-c6.json) include the
same 24 rejected mutations as the baseline.

| Version and transport | Execution | Transaction | STATICCALLs | Gas below cap |
|---|---:|---:|---:|---:|
| 4732c99 raw | 13,304,747 | 16,499,971 | 8 | 277,245 |
| c-6 raw | 12,279,635 | 15,474,859 | 8 | 1,302,357 |
| 4732c99 mode 3 | 13,648,337 | 16,504,557 | 9 | 272,659 |
| c-6 mode 3 | 12,623,225 | 15,479,445 | 9 | 1,297,771 |

The reader expands 22 caller/callee pairs, including `E4.mul` in
`Whir.query` and `Fold.mul` in five callers. The final 46,586-byte
object splits at the same three routes. The c-6 proof imports `Planned`
and pins `ArtifactSat0.code` at
`0x50f77c35283ff39808f27af1d1fbc392f93362e3`. Its 216 generated
modules comprise 34 for the satellite and 182 for Main.
`adder verify` and `adder audit` passed, including sequential kernel replay
and both built-in tamper checks. The compositional `Runs` theorem depends
only on `[propext, Quot.sound]`. All 11 external tamper tests passed.
The raw transaction remains above both reference verifiers.
The sections below record the original z-1 measurements and proof.
Use commit `a828861` for c-6 and `4732c99` for z-1. Disabling inlining
on c-7 still permits hot scheduling and replication.

## Stage z-1 baseline

Stage z-1 compiles [one verifier (`src/Main.lean`)](ziren-sources.md#monolith) into **two EVM contracts**.
The automatic partition reduces deployment gas and calls substantially. Verification
costs more than either reference on this fixture. Both transports fit Osaka's
16,777,216 gas transaction limit, with 277,245 gas left for raw and 272,659 for
mode 3. A proof with a different rejection-sampling path may cost more.

## What Lean proves

`adder verify` checked the complete raw bundle with `Adder.GenBundle` under
Lean 4.33.0. The 232 proof modules comprise 35 for the satellite and 197
for Main. The final theorem in
`.adder/Statements.lean` is

```lean
theorem Verified.bytecode (cd : Adder.Call)
    (pin0 : cd.chain.codeAt 0x8d070f6dc4ee87fda292dfaae585fd6839a03994 =
      ArtifactSat0.code) :
    Adder.Runs cd Verified.code (Adder.Outcome.of (verify cd))
```

For every call, the modeled Main bytecode has the outcome of the Lean
entry provided the chain has the proved satellite bytes at the pinned
address. The proof covers the dispatch and return paths across the cut.
The chain supplies the hash function and precompiles. The model leaves gas
and physical memory unbounded, so fitting the Osaka cap is a separate
measurement. The Solidity mode 3 decoder is outside this theorem.

`adder audit` passed. It regenerated the proof, matched all 22,438 bytes
of Main against `Verified.code`, scanned 21 project files and four core
files, and ran `leanchecker` sequentially on `Export`, all 232 proof
modules and `Statements`. The audit took 918 seconds with two Lean threads.
I also decoded the code literals for both contracts from the generated
proofs and compared them byte for byte with the runtime files. The fresh
build after comment corrections reproduced all 21 compiled source modules,
232 generated proof files, the source claim and both deployed runtimes.

Lean reported exactly `[propext, Quot.sound]`. Both kernel checks rejected
tampering with Main's instruction table input, first with empty code and
then with the first opcode replaced by `INVALID`. A separate scan found
zero occurrences of `sorry`, `axiom` or `native_decide` in the verifier,
generated Lean files or changed non-core Lean modules.

## Osaka results

Each build ran on a separate fresh Anvil 1.7.1 Osaka node with the transaction
cap enabled and ordinary size checks. Both modes called the same deployed entry
for each reference. I used cached [stock](ziren-compact-verifier.md) artifacts
and the [two selected f-2c layouts](auto-optimization.md#ziren-compactshrink-after-the-c-1-through-c-3-merge).
All four reference transaction totals and f-2c deployment matched the requested
comparison. Stock deployment measured 144,547,894 gas, 905 less than the
supplied 144,548,799. Constructor addresses affect calldata costs. The
available artifacts do not establish the cause of the full discrepancy.

[Osaka measurements](../../benchmarks/ziren/baselines/osaka.json) list every address,
runtime size and deployment receipt cost, with call counts by reference
contract and by satellite function. A child created inside a
constructor is charged to its parent. Stock deployed 46 top-level contracts
and 3 children (49 runtimes, 658,679 B total, largest 23,850 B). The manual
split deployed 58 Adder modules, two dispatchers and one address table
(61 runtimes, 93,447 B total, largest 20,876 B). All runtimes fit EIP-170.
The preinstalled proxy is excluded from contract counts and deployment
costs. Its execution is included in the z-1 receipts.

| Verifier | Raw execution | Raw transaction | Mode 3 execution | Mode 3 transaction | Deploy, both modes |
|---|---:|---:|---:|---:|---:|
| OPSuccinct | 10,580,055 | 13,775,279 | 10,790,610 | 13,646,830 | 144,547,894 |
| f-2c, 58 manual Adder modules | 10,042,314 | 13,237,538 | 10,260,778 | 13,116,998 | 23,569,414 |
| z-1 | 13,304,747 | 16,499,971 | 13,648,337 | 16,504,557 | 10,031,769 |

Raw costs 2,724,692 gas more than stock and 3,262,433 more than f-2c.
Mode 3 costs 2,857,727 and 3,387,559 more respectively. Deploying both
transports saves 93.06% against stock and 57.44% against f-2c.
Execution gas subtracts 21,000 and ordinary calldata gas (3,174,224 raw or
2,835,220 compressed) from receipt gas. All six transactions exceed the EIP-7623 floor.

| Runtime | Bytes | Deployment gas | Address on the fresh node |
|---|---:|---:|---|
| Satellite | 22,307 | 4,842,511 | `0x8d070f6dc4ee87fda292dfaae585fd6839a03994` |
| Main | 22,438 | 4,902,385 | `0x6f3d9dbafaae3c4b4c8d148b8248090c9b34ab02` |
| Optional mode 3 decoder | 1,072 | 286,873 | `0x9fe46736679d2d9a65f0992f2272de9f3c7fa6e0` |

The raw bundle totals 44,745 B and **9,744,896 deployment gas**. Both
contracts use the standard preinstalled deterministic deployment proxy with
zero salt. The largest runtime has 2,138 B of EIP-170 headroom. The call tracer
counts 57 dynamic `STATICCALL`s for stock and 805 for f-2c in either mode.
The latter includes 804 Adder leaf calls and one enclosing WHIR call.
The raw z-1 trace has 8 calls. Six enter the Poseidon
permutation and one each enters the AIR and PCS transforms. Mode 3 adds a
third contract and one call, for 9 total. The decoder accounts for 343,590
extra execution gas. Smaller calldata saves 339,004 gas, leaving the compressed
transaction 4,586 gas more expensive.

The raw `adder profile` result matches the Anvil execution cost. Of that
total, stack manipulation and copy instructions account for 7,364,529 gas
(`PUSH*`, `DUP*`, `SWAP*`, `POP` and `*COPY`). The eight calls cost only
3,300 gas in account access charges. That figure excludes argument packing,
memory expansion and the work inside the satellite.

## Source and partition

The [staging script (`project.py`)](ziren-sources.md#monolith) checks the 206,726-byte raw
packet and constructs `verify(bytes,bytes32)` with selector `6b406341`, offset
64 and the caller's expected digest. The fixture hashes are staging checks.
The contract takes its proof bytes from calldata and checks the fixed profile,
public output binding, field encodings and proof relations. The size check
fixes the low two bits of `dataSize cd` to zero. Adding those bits to some
loop bounds keeps the loops symbolic while Lean checks the source equations.

| Phase | Source and state |
|---|---|
| Binding and transcript | [Main (`src/Main.lean`)](ziren-sources.md#monolith), [Wire (`src/Wire.lean`)](ziren-sources.md#monolith), [Initial (`src/Initial.lean`)](ziren-sources.md#monolith) and [Transcript (`src/Transcript.lean`)](ziren-sources.md#monolith) check canonical fields, public values, Poseidon, Keccak, 256 fractions and both initial MLEs. |
| GKR and chips | [Rounds (`src/Rounds.lean`)](ziren-sources.md#monolith) advances the same point, digest and claims through 21 layers. [Chips (`src/Chips.lean`)](ziren-sources.md#monolith) checks the link, bus, both endpoints, chip transcript and combination. |
| AIR and PCS | [Air (`src/Air.lean`)](ziren-sources.md#monolith), [Quartic (`src/Quartic.lean`)](ziren-sources.md#monolith), [Jagged (`src/Jagged.lean`)](ziren-sources.md#monolith) and [Reduction (`src/Reduction.lean`)](ziren-sources.md#monolith) evaluate the AIR, quartic, Jagged tensor, walk, reductions, terminal and closing checks. Only ancestors of the 567 needed tensor weights are expanded. |
| WHIR | [Whir (`src/Whir.lean`)](ziren-sources.md#monolith) and [Paths (`src/Paths.lean`)](ziren-sources.md#monolith) check five rounds with 45, 29, 21, 17 and 14 queries. The initial 45 use two paths each, giving 171 paths. The last claim combines nine affine values and four monomial sums. |

`split = "auto"` and `bounded_layout = true` preserve the 83 source functions
as relocatable frames. The 44,255-byte object would exceed EIP-170 by 19,679 B.
The compiler profiles the complete 206,852-byte raw ABI as a manifest test
expecting word 1. The two successful cuts measured 13,304,747 and 13,343,913
execution gas. A third ran out of gas. The winner's exported routes are
function 11 (permutation), 70 (AIR) and 91 (PCS). Main keeps the original
calldata. The satellite receives only frame arguments, including one mutable
array for each transform. No hand-authored dispatcher or per-stage addresses
are part of the Lean source.

[ZeroRuns.sol](ziren-sources.md#monolith) uses the pinned upstream
`HashDictionaryWire` decoder and solc 0.8.30 with IR optimization at 200 runs.
It reconstructs the full raw call in a single buffer. Mode 3 uses runs of at
least eight zero fields and a full-hash dictionary. This input reaches the
same Lean entry with the same profile, so the compressed transport is measured
separately and has no independent Lean PGO case. The call tracer checks
every byte forwarded by the deployed decoder against the raw ABI, including
padding. The decoder is outside the bytecode theorem.

## Compiler changes

* The array reader orders calldata-independent helpers first when
  `adder.closedFrames` is enabled. It checks source equations incrementally
  against the earlier helper definitions, keeping word arguments symbolic.
* Lowering names implicit length results for read-only array arguments, even
  when a function returns only scalars. A nested function can release its
  private scratch when every array result is rooted in an input. The proof
  generator checks the surviving prefix and proves borrowed parameters unchanged
  using the existing retention lemmas. The satellite uses the same recursive
  address layout as the scratch allocator. An explicit proof transports
  bounds across layouts only when the word and array values agree.
  Stubs take their scratch cursor from the highest live region index.
  A view can omit allocation headers, so counting visible regions can
  place the cursor inside a live payload.
* The ROM proof generator distinguishes copies of a literal at different
  offsets. The permutation reads four copies of one table, each with its own
  checked link between the graph node and the deployed bytes. The generator
  discharges side conditions as it builds each continuation. Indivisible
  theorems over 64 KiB get a size-dependent heartbeat budget up to 32 million.
* Bounded object layout gives spilling functions disjoint scratch, retries
  operand sets up to EVM's 16-slot reach and spends extra search on short
  shared helpers. Large bounded array projects can try object layout first.
  Partition reporting accounts for loop IDs between function IDs.
* The revm runner uses Osaka's transaction cap. A failed finalist after
  successful pilot profiling is excluded from the cost comparison. Every
  selected cut must pass the manifest.

## Evidence and limits

The source accepts the fixed raw ABI length and profile. It takes bounded
loops through the transcript and fails closed if a squeeze fails to find
four field elements within 64 draws. Neither exhaustive equivalence to
OPSuccinct nor soundness of the underlying proof system is established by
a compiler certificate. The fixture is the derived proof and key described in the
[provenance notes](ziren-compact-verifier.md#statement-and-provenance).
Native Lean evaluation returned `[1]`. Each successful receipt was followed
by an `eth_call` returning one 32-byte word equal to 1. The
[measurement script (`measure.py`)](ziren-sources.md#monolith) checks the submitted bytes
and deployed bundle runtimes, counts calls recursively with the call tracer,
and requires an explicit revert on all 16 raw and 8 mode 3 mutations.
Both paths cover selector, digest, header, mode, profile, final packet byte
and truncation. Raw also covers a noncanonical field equal to the modulus,
public output, fractions, GKR, an opening, reduction, WHIR and both an
early and the final Merkle path. Mode 3 also covers a malformed run.

[Bundle tests (`tamper.py`)](ziren-sources.md#monolith) exercise the production bundle loader
in an isolated copy. They check both
contracts for a changed size, hash, address or runtime. They also require
rejection of an empty satellite list and a missing manifest. The original
profile must pass before and after these ten checks. With a generated
statement present, an eleventh check supplies the satellite as Main to
`adder audit` and requires a byte-level mismatch.

`make test` passed all 229 active Rust tests. Three Lake integration tests
that the default suite skips also passed. They cover multiple scalar results
from a helper borrowing an array, relocated table reads, private scratch
inside a satellite, nested calls with live bounds and cold call boundaries.
`Adder.SatelliteTest` checked region adjacency, bound preservation and the
distinction between unchanged and updated arrays. Independent
`lake env leanchecker` runs passed on the 20 imported verifier modules and
all eight changed Adder modules.

| SHA-256 input | Digest |
|---|---|
| Raw packet | `3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa` |
| Raw ABI, 206,852 B | `b751006a076add2f541de6e265cf2f7e845e11641c385bbc927dba2c53623361` |
| Mode 3 ABI, 181,636 B | `f953e380eb33c96d1150cf29bda5145f3765d16a1a002eee77d7958f95ff02af` |
| Main runtime | `755037718b049749ca24f0579b242c1c5092f0a07e610816764bacacaf03e30e` |
| Satellite runtime | `d940d08d70307f2f40803613665aaa134b7449c73c9dfbf5b7d310055c42901d` |
| Theorem statement as hashed by `adder audit` | `70bf835cd279933a5839fcbcaea78bd4347aa2863bca14eaddf5fea4c799de40` |

## Replay

Run from the repository root with the pinned fixture and upstream checkout
under `.context/heldout/ziren-compact/`. Use Anvil 1.7.1, solc 0.8.30 and
the repository Lean toolchain. The work directory holds the manifest with
calldata, Lake outputs and generated proof sources.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
export RUST_MIN_STACK=33554432 PYTHONDONTWRITEBYTECODE=1
export TMPDIR="$PWD/.context/tmp"
mkdir -p "$TMPDIR"
D=$PWD/docs/design/ziren-monolith
A=$PWD/target/release/adder
P=$(mktemp -d "$TMPDIR/replay.XXXXXXXX")
cargo build --release --workspace
python3 "$D/project.py" "$P"
(cd "$P" && "$A" build && "$A" profile)
(cd "$P/.adder" && lake env lean "$D/Replay.lean" && lake env lean "$D/Parity.lean")
(cd "$P" && "$A" verify && "$A" audit)
python3 "$D/tamper.py" "$P" --adder "$A"
python3 "$D/measure.py" "$P" --solc solc
(cd formal && lake build +Adder.SatelliteTest +Adder.GenBundle)
cargo test --release --test project -- --ignored borrowed_array_results satellite_with_private_scratch cold_boundaries
make test
git diff 2729dee -- formal/Adder/{Lang,Plain,Evm,Check}.lean
```

To repeat the additional module checks, run these loops in the same shell.
The audit replays the selected entry module, `Export` for z-1 and
`Planned` for c-6, c-7 and z-2. The native replay uses the original `Export`.

```sh
(set -e
 cd formal
 for m in ArrLoop HeapRegion SatelliteArray Read ReadTest StepProof TurnProof GenArr GenBundle SatelliteTest
 do
   lake env leanchecker "Adder.$m"
 done)
(set -e
 cd "$P/.adder"
 for f in ../src/*.lean
 do
   m=$(basename "$f" .lean)
   if [ "$m" != Main ]; then lake env leanchecker "$m"; fi
 done)
```

The comparison used the following cached builds with
[OPSuccinct at f7fcb145](https://github.com/ProjectZKM/OPSuccinct/tree/f7fcb145efb4602369ab3a2282e166612286e3f9).
For the z-2 comparison, set `Z1`, `C6` and `C7` to the archived
`.adder/out` directories from `4732c99`, `a828861` and `42242e0`.
Omit those flags for any builds you wish to skip.

```sh
base=.context/heldout/ziren-compact
python3 "$D/measure.py" "$P" --solc solc \
  --z1 "$Z1" --c6 "$C6" --c7 "$C7" \
  --stock "$base/baseline" --manual "$base/recheck.8GMJWTyK"
```

The selected f-2c run directory must contain `build/`, `modules.txt` and the
34 auxiliary deployment receipts. It also needs the auxiliary creation
bytes under `.context/ziren-compact-replay/`. The script checks the auxiliary
addresses and runtime digests before using the address-bound f-2c entry.
The pinned fast replay has different binding and rounds layouts and costs
336,305 more gas per verification.
