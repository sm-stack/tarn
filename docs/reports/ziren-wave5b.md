# Wave 5b-opt · Ziren CompactShrink

[Surface source](../../benchmarks/ziren/src/Main.lean) · [Reproduction](../../benchmarks/ziren/README.md) · [Osaka receipts and trace totals](../../benchmarks/ziren/osaka.json)

The optimized verifier uses **9,994,005 gas raw** and **10,297,136 gas in
Mode 3** on the CompactShrink proof. It saves 586,050 gas (5.54%) and
493,474 gas (4.57%) respectively against OPSuccinct. The three-contract
raw bundle costs 10,248,344 gas to deploy. OPSuccinct costs 14.10× as much.

## Osaka comparison

Each pair is raw / Mode 3. Execution excludes the 21,000 base and calldata
charges. Deploy sums separate transaction receipts, including initcode,
code deposit and the deterministic deployer calls. The Adder counts exclude
the separate Mode 3 wrapper from the satellite column and include it in
Mode 3 deployment and bytes.

| Verifier | Execution gas | Deploy gas | Runtime bytes | Satellites |
|---|---:|---:|---:|---:|
| c-7 original | 11,598,892 / 11,942,482 | 11,175,925 / 11,462,798 | 51,183 / 52,255 | 2 |
| c-7 rebuilt with c-8 | 11,679,026 / 12,022,616 | 12,223,413 / 12,510,286 | 56,051 / 57,123 | 2 |
| c-8 | 11,420,977 / 11,764,567 | 12,532,344 / 12,819,217 | 57,489 / 58,561 | 2 |
| OPSuccinct | 10,580,055 / 10,790,610 | 144,547,894 / 144,547,894 | 658,679 / 658,679 | 48 auxiliaries |
| Wave 5b | 12,249,773 / 12,593,363 | 10,319,768 / 10,606,629 | 47,409 / 48,481 | 1 |
| **Wave 5b-opt** | **9,994,005 / 10,297,136** | **10,248,344 / 10,516,484** | **46,872 / 47,857** | **2** |

The original c-7 row is from [osaka-z2.json](../../benchmarks/ziren/baselines/osaka-z2.json)
under `c-7`. The [standalone c-7 run](../../benchmarks/ziren/baselines/osaka-c7.json) is also retained. The [c-8 record](../../benchmarks/ziren/baselines/osaka-c8.json) contains the
second c-7 row, c-8 at top level and OPSuccinct under `stock`. OPSuccinct
integrates transport and deploys 49 runtimes including three constructor
children. The Wave 5b figures are from
`benchmarks/ziren/osaka.json` at `3708260`.

Against Wave 5b, raw execution fell 2,255,768 gas (18.41%) and deployment
fell 71,424 gas. Raw execution is 1,426,972 gas below c-8. The
[manual f-2c verifier](../archive/compiler-opt-c8.md) used 10,042,314 raw
and 10,260,778 Mode 3 gas across 61 runtimes. This release saves 48,309
gas raw and spends 36,358 more in Mode 3. The old composition relied on
a dispatcher and entry outside its individual bytecode proofs.

These measurements cover one real proof. The same proof drives
profile-guided layout selection.

| Wave 5b-opt transaction | ABI bytes | Calldata gas | Total gas incl. 21,000 | Below Osaka cap of 2²⁴ by |
|---|---:|---:|---:|---:|
| Raw | 206,852 | 3,174,224 | 13,189,229 | 3,587,987 |
| Mode 3 | 181,636 | 2,835,220 | 13,153,356 | 3,623,860 |

ZeroRuns saves 339,004 calldata gas and adds 303,131 execution gas, down
40,459 from the original wrapper. The compressed transaction saves 35,873
gas overall. Both receipts exceed the EIP-7623 floor. The wrapper forwards
the exact raw ABI bytes in one STATICCALL. In either mode Main calls
sat_0 six times on route 6 and once on 111. It calls sat_1 once each on
59 and 79.

## Where the gas went

The revm opcode totals reconcile with both Osaka Anvil receipts after
subtracting base and calldata charges. Forge's named logs match execution
and deployment. Forge adds 2,500 gas per satellite to account for the
cold EXTCODEHASH in a separate Main deployment transaction.

| Opcode group | Raw gas | Mode 3 gas | Raw change vs Wave 5b | Raw change vs f-2c |
|---|---:|---:|---:|---:|
| PUSH, DUP, SWAP, POP and copies | 5,353,148 | 5,468,405 | −1,358,197 | −329,285 |
| Arithmetic and remaining operations | 3,571,075 | 3,608,260 | −633,318 | +336,406 |
| Control flow | 690,034 | 732,827 | −127,470 | +13,507 |
| Memory loads, stores and size | 154,128 | 259,424 | −139,283 | +74,560 |
| Keccak | 219,720 | 219,720 | 0 | +444 |
| Calls | 5,900 | 8,500 | +2,500 | −143,941 |

PUSH instructions cost 1,973,336 gas, DUP 1,696,722 and SWAP 1,512,198.
PUSH1 fell from 422,326 to 338,978 executions. Against f-2c, fewer copies
and calls offset the remaining compute and memory costs. The manual
modules read more operands directly from calldata and used paired WHIR
factors. The automatic bundle still uses arrays across the AIR, PCS and
WHIR stages. These comparisons include both source and layout changes.

### Hottest frames before optimization

Each row shows exclusive revm gas, excluding callees. Inlining changes
where work is attributed. In particular, the new `chipBlocks` helper
costs 30,904 gas in addition to the two `observeChips` entries.

| Frame | Wave 5b entries | Wave 5b gas | Release entries | Release gas |
|---|---:|---:|---:|---:|
| `E4.mul` | 5,713 | 1,868,151 | 5,237 | 1,623,470 |
| `Fold.mul` | 4,713 | 1,541,151 | 4,148 | 1,285,880 |
| `E4.reverse128` | 6,551 | 1,035,058 | 4,318 | 682,244 |
| `PCS.tensor` | 1 | 581,246 | 1 | 417,713 |
| `climb` | 171 | 551,075 | 171 | 536,852 |
| `observeChips` | 2 | 497,700 | 2 | 4,534 |
| `Whir.horner` | 126 | 467,334 | 126 | 460,278 |
| `Whir.monoMul` | 1,371 | 448,317 | 1,247 | 386,570 |
| `Whir.mono` | 4 | 446,017 | 4 | 332,212 |
| `GKR.cubic` | 378 | 399,421 | 378 | 243,373 |
| `GKR.reduceLayer` | 21 | 357,630 | 21 | 268,037 |
| `AIR.permutation` | 1 | 351,141 | 1 | 266,227 |
| `Whir.foldRow` | 126 | 350,714 | 126 | 327,838 |
| `PCS.bucket` | 49 | 329,420 | 49 | 320,915 |
| `Whir.affine` | 9 | 184,799 | 9 | 123,237 |
| `FS.squeeze` | 314 | 160,422 | 314 | 153,480 |
| `PCS.tables` | 1 | 154,121 | 1 | 142,084 |
| `combine` | 1 | 152,837 | 1 | 69,528 |
| `Whir.query` | 5 | 122,326 | 5 | 118,801 |
| `AIR.dot` | 7 | 116,274 | 7 | 116,232 |

## Deployed code

SHA-256 covers decoded runtime bytes. The wrapper includes the address
of Main. The deployment totals above include deterministic deployment
of each Adder contract and a separate wrapper creation for Mode 3.

| Runtime | Bytes | Deploy gas | SHA-256 |
|---|---:|---:|---|
| Main | 21,403 | 4,676,850 | `9a64afed9154ba7ea9c28fb13d211001a950961fa9942cc323e1c256e4f73cd5` |
| sat_0 | 9,642 | 2,108,997 | `9b2b9fe4e8290aab7def858689dc7fc219b4df23ba4e3f6b38fe4fe40492ad3e` |
| sat_1 | 15,827 | 3,462,497 | `22de7fedfcc48032cd7c614f0241481d9fbc26b701894559cb314445462b7761` |
| ZeroRuns (outside proof) | 985 | 268,140 | `79c22261d4cf41e5b461210cf721445ae1d9c674ec95f2cdd21621c32cf180d1` |

Main's constructor checks both EXTCODEHASH pins. Forge first verifies
that the original initcode succeeds via CREATE. It then substitutes each
satellite independently and checks that creation fails, avoiding a false
positive from a CREATE2 address collision.

| Satellite | Address | Keccak-256 |
|---|---|---|
| sat_0 | `0xeb90aaa367ca3b58a668c890e1dec0e4b6ee38e9` | `0x7129f4f08b1fa21d7537fced7aca037809a55e6e65da1581ead1ee05e016ddf3` |
| sat_1 | `0xf58c05a6d8c7d626407d00c09a92329b2ed97629` | `0x18ed9afe0d09397112711c93685f78b7afc76f71f283d137ed7ce4c417a7a319` |

## Source and compiler

The [profile](../../benchmarks/ziren/src/Params.lean) fixes the ABI, program
root, wire offsets and dimensions. The arithmetic uses KoalaBear with
p = 0x7f000001 and X⁴ = 3. The [entry](../../benchmarks/ziren/src/Main.lean)
checks the packet, public output, GKR, AIR, jagged PCS and WHIR. The
[manifest](../../benchmarks/ziren/Adder.toml) selects the frame boundaries.
The Solidity adapter reconstructs the raw call for Mode 3.

The manifest names 96 frame boundaries, with automatic splitting capped
at five contracts. The [optimizer](../../src/project/optimize.rs) adds a
32-place trial at 10,000 runs or more, preserving the 14-place trials.
The release search compared three sets of seven layouts with up to 16
hot frames per set. The winner used `--beam 6 --moves 4 --places 32`
with lane and deep-hot scheduling. It inlined 24 caller/callee pairs,
including extension addition and subtraction, KoalaBear scales and sum,
and lane normalization in AIR and Horner. The 46,327-byte monolith grew
by 545 bytes after splitting. The fast layout used 11,267,146 gas.
The winning layout saved a further 1,273,141 with no proof fallback.

| Search stage | Lowest raw gas on the valid proof |
|---|---:|
| Fast split | 11,267,146 |
| After inlining trials, before hot scheduling | 10,760,348 |
| First set of seven layouts | 10,298,025 |
| Second set | 10,014,129 |
| Third set | 9,994,005 |

These are revm measurements of candidate cuts. The search discarded
reverts and out-of-gas results. Only the winner went through full
verification and audit. Each set has a different inlining plan, so
the difference between sets does not isolate the effect of spill depth.

### Changes to the verifier

- **GKR and MLE.** Keep the 12 mutable header words. Read proof values
  directly from calldata, eliminating the 821-word staging copy. Use one
  byte-swap network for two adjacent little-endian extension elements.
- **Arithmetic and AIR.** For B = 2¹²⁸, multiplying the odd product by B
  modulo B² − 3 rotates its lanes and triples the wrapped coefficient.
  Poseidon2 keeps the 15 non-leading state elements in 64-bit lanes
  between internal rounds, avoiding repeated packing and spreading.
- **Chips.** Each transcript has 91 blocks. Twelve cross vector headers.
  Hash the remaining 79 in contiguous runs. A separate serializer builds
  both 9,100-byte streams and checks the resulting digests.
- **Jagged PCS.** Resolve the fixed permutation of 567 tensor indices in
  the low ten bits of each monomial. This removes a copy loop and shrinks
  scratch space from 2,100 to 1,166 words. Accumulate the 565 products
  in 128-bit lanes before reducing. Each summand fits in 66 bits.
  All 567 remapped monomials match the original table after applying
  the inverse of the old `tensorSlots` permutation.
- **WHIR.** Precompute seven pairs of linear factors and reuse their
  coefficients over the four query sets. A single odd factor precedes
  the paired loop for the 15-coordinate case. All 112 nonterminal queries
  and 14 terminal comparisons share one Horner routine. Compact the 32
  final coefficients once for all nine affine folds. The aggregate check
  now contributes to the validity bit returned to Main.
- **Mode 3.** The Solidity wrapper reserves one output buffer and clears
  the ABI padding. The decoder fills every field, including zero runs.
  Hash references must point behind the output cursor. Literal runs must
  fit in the remaining space, and the input cursor must finish exactly at
  the end. The decoder and wrapper are outside the Lean theorem.

### Proof generation

The original Wave 5b search rejected two faster layouts at rewrite 10/13.
The squeeze routine read the high half of a digest. Replacing SHR operands
`[4, 10]` with `[4, 8]` removes a zero-distance left shift, which can truncate
an arbitrary natural to one EVM word. [Simplify](../../formal/Adder/Simplify.lean)
now derives the 256-bit bound for both hash nodes from the existing
`Values.keccak` and `Values.hash` hypotheses. [Kernel tests](../../formal/Adder/AlgebraTest.lean)
accept these cases and reject an unconstrained input and a different shift.

A second failure occurred on entry to `Whir.horner`. An inner loop had
forwarded the array to a new node while the stack still named the old
length. [GenArr](../../formal/Adder/GenArr.lean) uses the argument base to
find the live region and requests a length proof through `payloadView`.
The existing `aenterOk` check still validates the entire function entry.
Regression tests distinguish a live argument from a hidden region and
a node passed in another argument position.

The weights array is allocated inside `Whir.pairWeights` and remains
live after return. The generator originally expected the callee to
restore the old heap. [HeapRegion](../../formal/Adder/HeapRegion.lean)
now proves `WordCopy.afterAllocCall` for a function that returns one
fresh header and payload. It checks that the caller's live regions and
pointers fit the preserved prefix, then applies the ordinary return
rule in the extended layout. Later calls use the same logical bounds
in that layout. Tests reject dropping a region or retaining a pointer
into the new payload.

The original port also added imported frame support and preserved
array-loop failure ordering. The small loop bounds in Params still use
a zero-masked witness to keep them symbolic during elaboration. Independent
satellite frames use local witnesses to avoid depending on calldata.

## What the checks cover

For every modeled call `cd` where `cd.chain.codeAt` at each pinned address
equals the corresponding `ArtifactSat0.code` or `ArtifactSat1.code`,
`Verified.bytecode` states

```lean
Adder.Runs cd Verified.code (Adder.Outcome.of (verify.asWords cd))
```

This covers successful returns and reverts. Each satellite establishes its
own entry semantics and two dispatch lemmas. Main uses them under the
two code pins. The model takes hashing from the chain and does not bound
physical memory or gas. The claim is source-to-runtime correspondence.
STARK soundness, the Solidity transport and deployment remain outside
the theorem.

- Native Lean accepted the raw proof and reconstructed it byte for byte
  from Mode 3. It rejected 16 raw mutations and four forwarded mutations.
  The independent decoder rejected four malformed transports.
- Arithmetic and byte reversal checks covered 49 edge and 10,000 seeded
  pairs. WHIR checks covered 81 fixture rows, 81 maximum-value rows,
  2,592 seeded rows and 14 corrupted terminal slots. The native executable
  also checked tensor sums and WHIR monomials against separately reduced
  products, individual linear factors and scalar Horner evaluation.
- All five Forge tests passed with gas reporting. Forge and Anvil each
  checked both valid calls and all 24 reverts on the release bundle.
- All 246 Rust library tests and the wide split option regression passed.
  The 14 c10/c12b fixture projects passed all 32 fast cases.
- The [tamper harness](../../benchmarks/ziren/tamper.py) rejected all 15
  changes in a disposable copy. It changed each runtime, size, address
  and hash, emptied the satellite list, removed the manifest and supplied
  a satellite in place of Main.

## Verification and timing

The commands use Lean 4.33.0 with `LEAN_NUM_THREADS=2`, `CHECK_JOBS=1`
and `CARGO_BUILD_JOBS=2`. The release build used the local layout cache
and reran the partition search. The generator changes for returning a
fresh allocation leave the deployed byte strings unchanged. Wall times
below reflect warm local builds on `3708260` plus this change.

| Command | Wall seconds | Result |
|---|---:|---|
| `adder build -j 2` | 169.22 | Selected Main and two satellites at 9,994,005 gas |
| `adder verify -j 2` | 843.36 | Checked 34 Main, eight sat_0 and 13 sat_1 proof modules |
| `adder audit -j 2` | 558.35 | Passed compiled type checking and fresh kernel replay |
| `adder test` | 29.12 | Fast layout accepted CompactShrink at 11,267,146 gas and rejected the missing packet at 93 gas |

A second `adder build -j 2` with the final proof generator took 173.06
seconds. It selected the same layout without proof fallback. All three
runtime and creation files and the bundle manifest matched the verified
copies byte for byte. The 55 proof modules, `Planned`, `Statements` and
`AuditReplay` were unchanged. Forge passed again and the repeated Anvil
and revm run reproduced `osaka.json` byte for byte.

The audit ran `leanchecker --fresh AuditReplay` over the full import
closure. Its 78 direct imports cover 55 proof modules, 21 source modules,
`Planned` (which includes Main) and `Statements`. The audit matched all
21,403 bytes of Main to `Verified.code` and checked both satellite pins.
Lean reported only `[propext, Quot.sound]`. Both built-in tamper checks
passed. The instruction table rejected empty code and a runtime with
the first opcode replaced by INVALID. The SHA-256 of the `Verified.bytecode` statement is
`8a84ef448cddfabb3a38d216a14b9b64bda6242bf8b1dcdec17c7d5a0cd073d4`.

**Zero protected-file diff.** Git found no changes in
`formal/Adder/{Lang,Plain,Evm}.lean` against `55f6ba9` or in
`formal/Adder/Check.lean` and `build.rs` against `df6ec75`. The audit
source scan passed for 22 project files and four core files.
