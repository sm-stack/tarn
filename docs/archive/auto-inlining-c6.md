# Automatic frame placement in Adder

On the pinned Ziren proof, automatic placement and the loop layout it
enables save **1,025,112 execution gas (7.70%)**. The bundle still makes
eight external calls. It costs 496,296 more gas to deploy, so one successful
raw verification on this input covers the extra deployment cost. The result
remains 1,699,580 raw transaction gas above OPSuccinct and 2,237,321 above
f-2c. Neither stretch target was reached.

## How to use it

Add representative `[[test]]` cases and run `adder build`, then `adder profile`.
Automatic placement is on by default. The following table in `adder.toml`
keeps the source frame choices for comparison.

```toml
[build]
inline = "never"
```

Omit the setting or use `inline = "auto"` to restore the competition.
`--fast` skips the extra source exports. The setting controls source frame
placement only. The usual backend optimizations still run. An annotation
can still be useful to expose a large stage or an array boundary for
partitioning. The compiler does not discover arbitrary array partitions
inside a completely flat definition.

## What competes

1. **Start with the original export.** The reader ordinarily keeps eligible
   `@[plain_fn]` declarations and expands ordinary helpers. Single-contract
   builds retain the existing gas competition, including the depth-based
   scalar and tuple expansion planner. When no frames are present, the new
   alternative finds repeated local arithmetic in `src/Main.lean`. It counts
   arithmetic operations in the Lean syntax map, ranks by
   `(sites − 1) × operations` and tries sharing up to eight leaves with
   4–128 recorded arithmetic operations. Loops, recorded calls and array
   operations disqualify a leaf. Lean checks for one to four word inputs
   and one word result before marking it in the alternative export. The
   candidate must pass the usual layout, size and workload checks. This
   pass needs a readable original export.
2. **Profile the linked bundle.** A large bounded array project can go
   directly to relocatable objects. The ordinary partitioner first finds
   legal cuts and runs a pilot. For each manifest transaction it maps each
   executed jump back through the module address and relocated PC to the
   object's original call site. It sums site counts by caller and callee,
   and separately by callee. A measured zero stays cold for expansion.
   Without cases the prior is eight turns per level of the deepest
   enclosing loop propagated through the call graph. This can overestimate
   a cold use of a shared function.
3. **Budget expansion per module.** Each choice covers all sites of a
   particular leaf in one kept caller, including its nested turns. Skip
   Main, leaves with arrays, nested calls, loops, requirements or stops,
   more than 64 graph nodes, more than five inputs including the scratch
   cursor, or anything other than one output. Require at least eight hits
   per site on average. For `n` sites, charge
   `n × max(object bytes including data, 4 × nodes)`. Rank by
   `hits × (24 + 3 × (inputs + outputs))` per charged byte, with total
   callee hits and names breaking ties. The 24 estimates two jumps,
   destinations and return/target pushes. The rest estimates stack moves.
   These estimates can be wrong when expansion causes spills.
4. **Try two deterministic plans.** Relative to the highest average
   hits per site, use thresholds of one third and one eighth (integer
   division). Cap added nodes per pair at 96 and 192 respectively, per
   caller at 144 and 192, and per plan at 2,048. Debit each choice against
   its caller's module headroom. Skip duplicate plans. The original cut
   aims at 22,500 B. Trials can spend the reserve up to 24,576 B, subject
   to any explicit byte cap. Re-export, lay out with a bounded stack
   search, try repeated-literal reuse, immediate offsets, aligned turns
   and fused counters, and partition the new objects afresh. The linker
   checks actual sizes including dispatch, stubs and data. The proof
   weight cap and independent satellite restrictions still apply.
5. **Keep a passing winner.** Each cut must return or revert as expected on
   every case. Compare summed revm execution gas across all cases, retaining
   the original bundle on ties. A failed export, layout, cut or replay
   cannot displace it. With no cases compare estimated cut and remaining
   frame transition costs times optimizer runs plus 200 gas per linked
   byte. Static estimates give no gas guarantee. The planner bounds work
   but cannot guarantee proof time, availability of a feasible initial cut
   or optimality on unseen inputs.

## Proof boundary

The selected plan travels with the other proof inputs in
`.adder/out/<name>.frames`. A name expands the helper globally, `name@d`
sets a minimum loop depth, `name@caller` selects one kept array caller and
`+name` requests sharing a local definition. Lean elaborates the same
source in `Export` or `Planned`. In a selected frame equation the reader
keeps the expanded leaf concrete on both sides. Elsewhere the same leaf
can still appear as a parameter of the shared source table. The kernel
checks these equations and the link to the original entry. Re-export can
renumber bodies, so the winning graph, plans and module imports must
agree for both Main and its satellites.

For a split array bundle with remote calls and a generated continuation
over 512 KiB, the generator factors loop bodies into auxiliary theorems.
Lean's `mkAuxTheorem` abstracts the dependencies of each proof, and the
kernel checks both the auxiliary lemmas and the enclosing theorem. The
elaborator omits editor information for the large term. This reduced
peak memory on the 1 MB Ziren continuation, which had reached the
per-process memory guard when checked as a single theorem.

The Ziren theorem is `Adder.Runs cd Verified.code (Adder.Outcome.of (verify cd))`
for every call with the proved satellite bytes at its pinned address. The
model supplies hashes and precompiles and leaves gas and physical memory
unbounded. The optional Solidity mode 3 decoder is outside the theorem.
No PGO counts or gas assumptions occur in the proof. The four trusted
files and verifier source are unchanged.

## Fresh Osaka measurements

Both builds used a fresh Anvil 1.7.1 with Osaka limits, the standard
preinstalled CREATE2 proxy, zero salt and solc 0.8.30 for the decoder.
The SHA-256 of the 206,726-byte raw packet is
`3c1956176355f969d4be61c99d43448a4e3b957f7b3677d545c88c99f2c264aa`.
The raw ABI costs 3,174,224 calldata gas for 206,852 bytes. Mode 3 costs
2,835,220 for 181,636 bytes. Execution subtracts calldata and 21,000 gas
from the transaction receipt. Both builds rejected all 16 raw and eight
compressed mutations. [Recorded results](../../benchmarks/ziren/baselines/osaka-c6.json)
include addresses, per-contract receipts, route counts and mutation names.

| Metric | 4732c99 | c-6 | Change |
|---|---:|---:|---:|
| Raw contracts | 2 | 2 | 0 |
| Main bytes | 22,438 | 23,266 | +828 |
| Satellite bytes | 22,307 | 23,810 | +1,503 |
| Main deployment | 4,902,385 | 5,077,267 | +174,882 |
| Satellite deployment | 4,842,511 | 5,163,925 | +321,414 |
| Bundle deployment | 9,744,896 | 10,241,192 | +496,296 |
| Both transports including 1,072 B decoder | 10,031,769 | 10,528,065 | +496,296 |
| Raw STATICCALLs | 8 | 8 | 0 |
| Raw execution | 13,304,747 | 12,279,635 | −1,025,112 |
| Raw transaction | 16,499,971 | 15,474,859 | −1,025,112 |
| Mode 3 STATICCALLs | 9 | 9 | 0 |
| Mode 3 execution | 13,648,337 | 12,623,225 | −1,025,112 |
| Mode 3 transaction | 16,504,557 | 15,479,445 | −1,025,112 |

The release build compared these cuts on the manifest's raw case. A cut
that ran out of gas was excluded. The optimizer selected the lowest
execution cost, without charging the extra deployment cost to this case.

| Placement | First cut | Second cut | Third cut |
|---|---:|---:|---:|
| Source frames | 13,304,747 | 13,343,913 | Out of gas |
| 9 pairs | 12,876,745 | 12,922,483 | 12,915,911 |
| 22 pairs | 12,279,635 | 12,325,373 | 12,318,801 |

The 22 selected caller/callee pairs removed 17,090 frame entries. Replaying
the same expansion with the original bounded layout consumed 12,800,196
gas. That isolates 504,551 gas saved by placement and a further 520,561 by
layout on this expanded graph. Savings vary by caller. In an earlier trial
expanding both multiplication and compaction in `Whir.mono` increased
cost, while the selected plan expands compaction alone there.

| Raw execution category | Before | After | Change |
|---|---:|---:|---:|
| Compute | 4,221,477 | 4,200,795 | −20,682 |
| Copies | 7,364,529 | 6,786,220 | −578,309 |
| Control | 1,053,323 | 745,703 | −307,620 |
| Memory | 442,398 | 323,897 | −118,501 |
| Calls | 3,300 | 3,300 | 0 |
| Hash | 219,720 | 219,720 | 0 |

## Project comparisons

| Project or case | Before B | After B | Before gas | After gas |
|---|---:|---:|---:|---:|
| mix, both cases each | 334 | 334 | 4,420 | 4,420 |
| routes, two plus three | 66 | 66 | 109 | 109 |
| routes, short call | 66 | 66 | 105 | 105 |
| starter, two plus three | 42 | 42 | 84 | 84 |
| starter, short call | 42 | 42 | 59 | 59 |
| v15, seed | 10,749 | 10,749 | 1,674,408 | 1,674,408 |
| v15, bad challenge | 10,749 | 10,749 | 1,674,731 | 1,674,731 |
| v32, seed | 17,680 | 17,680 | 1,138,211 | 1,138,211 |
| v32, bad challenge | 17,680 | 17,680 | 1,138,536 | 1,138,536 |

The five projects also matched the baseline runtime, creation bytecode,
frame plans and complete profiles byte for byte. `make test` and
`make check` passed with 236 active Rust tests and all ten test and example
directories. Separately, regenerating the low-level graphs and running
each directory's optimizer commands in scratch space reproduced all 86
tracked runtime files and all 86 gas-model files exactly.

The [integration test](../../src/project/smoke.rs) compares a tagged
loop helper with placement disabled (96 B, 564 gas), automatic placement
(82 B, 384 gas) and an ordinary definition (82 B, 384 gas). A separate
ordinary helper called four times stays expanded at 189 B and 346 gas.
A 120 B budget selects a shared 101 B runtime costing 472 gas.

## Checks and artifact identity

A separate release build reproduced both bytecode files, the selected Lean
export and graph, the frame and linker plans, the proof inputs and the
Osaka measurements. The code literals extracted from the generated Lean
modules match the deployed runtimes byte for byte.

| SHA-256 | Digest |
|---|---|
| Main runtime | `8e206ddc3cbce593c501bd8891508abff0c587e45f8a81c00f56b6a18fc22114` |
| Satellite runtime | `6fe52efbdb832c14114b1da2d8ae4353e2d8df1d8e984c743a7eccd4db0afb3f` |
| Audited theorem statement | `363f6ef1c80a22b4ebbd39494c9ea03249fe3639179fe0828425ebb43ad7285a` |

`adder verify` checked the compositional `Runs` theorem, including 34
satellite modules and 182 Main modules. It reported exactly
`[propext, Quot.sound]` and rejected both built-in corruptions. The
successful verification peaked at 5,156 MiB for one process. `adder audit`
matched all 23,266 Main bytes, scanned the 21 project and four core files,
and replayed `Planned`, all 216 proof modules and `Statements` sequentially
in `leanchecker`. The audit passed in 802 seconds with a peak process RSS
of 3,263 MiB. Native Lean
evaluation returned `[1]`. The external tamper script rejected
all 11 changes, including the satellite supplied as Main. Separate
`leanchecker` runs passed on the 20 imported verifier modules, the original
`Export` and ten Adder modules including the reader, generators and
`Adder.TurnProof`.

## Reproduction

Follow the [Ziren replay instructions](ziren-monolith.md#replay) on each
revision with separate staging directories. Run `adder profile` on each
saved bundle using the c-6 binary for the per-contract breakdown.
Run the focused consumer test with
`cargo test --release --test project automatic_frame_placement -- --ignored`.

## Exclusive gas per frame

Each revm step is charged once, using the executing contract and the
linked frame range. Main's call stubs and the satellite dispatcher have
separate rows. A call's forwarded child work is charged to the child.
Inlined work moves into the caller, so a leaf's reduction alone overstates
savings. The rows sum to 13,304,747 before and 12,279,635 after.

| Contract | Frame | Entries before | After | Gas before | After | Change |
|---|---|---:|---:|---:|---:|---:|
| Main | `E4.mul` | 8,148 | 7,084 | 2,656,248 | 2,309,384 | -346,864 |
| Satellite | `Fold.mul` | 4,682 | 1,151 | 1,526,332 | 375,226 | -1,151,106 |
| Main | `E4.reverse128` | 7,597 | 5,679 | 1,291,490 | 965,430 | -326,060 |
| Main | `Main` | 1 | 1 | 636,264 | 633,584 | -2,680 |
| Satellite | `PCS.tensor.counted` | 1 | 1 | 591,449 | 800,788 | +209,339 |
| Main | `climb.counted` | 171 | 171 | 583,936 | 584,616 | +680 |
| Main | `Whir.horner.counted` | 126 | 126 | 459,270 | 464,814 | +5,544 |
| Satellite | `PCS.bucket.counted` | 49 | 49 | 396,662 | 685,559 | +288,897 |
| Main | `E4.plus` | 6,856 | 2,322 | 377,080 | 127,710 | -249,370 |
| Main | `GKR.reduceLayer.counted` | 21 | 21 | 363,748 | 437,500 | +73,752 |
| Satellite | `AIR.permutation.counted` | 1 | 1 | 340,136 | 336,794 | -3,342 |
| Main | `GKR.cubic.counted` | 378 | 378 | 330,988 | 409,234 | +78,246 |
| Main | `Whir.query.counted` | 5 | 5 | 329,648 | 793,952 | +464,304 |
| Main | `Whir.mono.counted` | 4 | 4 | 322,266 | 460,756 | +138,490 |
| Main | `Whir.affine.counted` | 9 | 9 | 215,940 | 215,859 | -81 |
| Main | `Lanes.compact` | 1,385 | 126 | 207,750 | 18,900 | -188,850 |
| Main | `E4.minus` | 3,240 | 1,413 | 197,640 | 86,193 | -111,447 |
| Main | `observeChips.counted` | 2 | 2 | 193,859 | 193,511 | -348 |
| Satellite | `PCS.tables.counted` | 1 | 1 | 180,265 | 288,165 | +107,900 |
| Main | `FS.squeeze.counted` | 314 | 314 | 170,107 | 170,107 | +0 |
| Main | `Lanes.normalize` | 1,008 | 0 | 151,200 | 0 | -151,200 |
| Satellite | `Fold.plus` | 2,038 | 908 | 112,090 | 49,940 | -62,150 |
| Satellite | `AIR.dot.counted` | 7 | 7 | 110,269 | 291,571 | +181,302 |
| Satellite | `PCS.makeBasis.counted` | 8 | 8 | 95,104 | 140,656 | +45,552 |
| Main | `combine.counted` | 1 | 1 | 82,413 | 93,253 | +10,840 |
| Main | `Whir.initialRow.counted` | 45 | 45 | 79,200 | 99,990 | +20,790 |
| Main | `Whir.paths.counted` | 126 | 126 | 78,273 | 78,273 | +0 |
| Satellite | `Fold.minus` | 1,251 | 432 | 76,311 | 26,352 | -49,959 |
| Satellite | `AIR.packed` | 464 | 464 | 69,600 | 69,600 | +0 |
| Main | `interaction` | 108 | 108 | 67,585 | 64,981 | -2,604 |
| Main | `bus.counted` | 1 | 1 | 63,881 | 61,109 | -2,772 |
| Main | `Whir.rounds.counted` | 1 | 1 | 62,851 | 62,806 | -45 |
| Main | `power` | 126 | 126 | 60,858 | 60,858 | +0 |
| Main | `stub 70` | 1 | 1 | 58,353 | 58,278 | -75 |
| Main | `mle.counted` | 2 | 2 | 56,040 | 54,696 | -1,344 |
| Main | `stub 91` | 1 | 1 | 45,453 | 45,453 | +0 |
| Satellite | `KB.sbox` | 192 | 192 | 42,624 | 42,624 | +0 |
| Satellite | `KB.permute.counted` | 6 | 6 | 42,054 | 42,054 | +0 |
| Satellite | `PCS.evaluate.counted` | 1 | 1 | 32,348 | 32,170 | -178 |
| Main | `enable.counted` | 7 | 7 | 31,052 | 31,052 | +0 |
| Main | `endpoints.counted` | 2 | 2 | 29,515 | 29,515 | +0 |
| Main | `reduceSecond.counted` | 1 | 1 | 29,219 | 29,219 | +0 |
| Main | `basis.counted` | 7 | 7 | 29,070 | 29,070 | +0 |
| Satellite | `KB.full.counted` | 12 | 12 | 28,824 | 28,824 | +0 |
| Satellite | `KB.scale3` | 120 | 120 | 24,720 | 24,720 | +0 |
| Satellite | `KB.scale1` | 120 | 120 | 24,720 | 24,720 | +0 |
| Satellite | `KB.scale0` | 120 | 120 | 24,720 | 24,720 | +0 |
| Satellite | `KB.scale2` | 120 | 120 | 24,720 | 24,720 | +0 |
| Main | `checkLayer.counted` | 21 | 21 | 24,129 | 24,129 | +0 |
| Satellite | `AIR.constantPart.counted` | 1 | 1 | 23,643 | 23,643 | +0 |
| Satellite | `dispatch` | 8 | 8 | 21,218 | 20,876 | -342 |
| Main | `quartic.counted` | 1 | 1 | 19,988 | 19,988 | +0 |
| Main | `PCS.half` | 48 | 48 | 17,136 | 17,136 | +0 |
| Main | `PCS.samples.counted` | 1 | 1 | 15,033 | 15,033 | +0 |
| Satellite | `PCS.walk.counted` | 1 | 1 | 14,892 | 14,892 | +0 |
| Satellite | `Lanes.cube` | 148 | 148 | 12,284 | 12,284 | +0 |
| Main | `evaluateLine` | 42 | 42 | 11,718 | 11,718 | +0 |
| Main | `interpolate` | 126 | 126 | 10,962 | 10,962 | +0 |
| Main | `PCS.weights` | 24 | 24 | 10,896 | 10,896 | +0 |
| Main | `Whir.step.counted` | 16 | 16 | 8,872 | 8,872 | +0 |
| Satellite | `AIR.gates.counted` | 1 | 1 | 7,966 | 7,966 | +0 |
| Satellite | `KB.m4` | 216 | 216 | 7,776 | 7,776 | +0 |
| Main | `PCS.terminal.counted` | 1 | 1 | 7,410 | 7,410 | +0 |
| Main | `verifyRounds.counted` | 1 | 1 | 7,339 | 7,458 | +119 |
| Main | `foldPair` | 72 | 72 | 6,912 | 6,912 | +0 |
| Satellite | `AIR.convolution` | 8 | 8 | 6,576 | 6,576 | +0 |
| Satellite | `KB.diagonal` | 24 | 24 | 6,192 | 6,192 | +0 |
| Main | `PCS.transition` | 24 | 24 | 6,192 | 6,192 | +0 |
| Satellite | `AIR.extRow` | 4 | 4 | 6,020 | 6,020 | +0 |
| Main | `absorb.counted` | 1 | 1 | 5,158 | 5,158 | +0 |
| Satellite | `AIR.baseRow` | 4 | 4 | 5,008 | 5,008 | +0 |
| Main | `PCS.line` | 55 | 55 | 4,785 | 4,785 | +0 |
| Satellite | `AIR.project` | 12 | 12 | 4,476 | 4,476 | +0 |
| Main | `stub 11` | 6 | 6 | 4,306 | 4,306 | +0 |
| Satellite | `AIR.select.counted` | 1 | 1 | 3,988 | 3,976 | -12 |
| Satellite | `KB.sum4` | 120 | 120 | 3,720 | 3,720 | +0 |
| Main | `PCS.interpolate` | 24 | 24 | 3,384 | 3,384 | +0 |
| Satellite | `AIR.residual.counted` | 1 | 1 | 3,314 | 3,302 | -12 |
| Main | `Whir.aggregate.counted` | 1 | 1 | 2,543 | 2,541 | -2 |
| Main | `draw.counted` | 3 | 3 | 2,382 | 2,382 | +0 |
| Main | `Whir.batch.counted` | 1 | 1 | 1,241 | 1,241 | +0 |
| Main | `Whir.finalDigest.counted` | 1 | 1 | 1,103 | 1,103 | +0 |
| Main | `PCS.closing` | 1 | 1 | 706 | 706 | +0 |
| Main | `weights` | 1 | 1 | 412 | 412 | +0 |
| Main | `rootHalf` | 2 | 2 | 362 | 362 | +0 |
| Satellite | `AIR.evaluate.counted` | 1 | 1 | 312 | 306 | -6 |
| Main | `outcome` | 1 | 1 | 166 | 157 | -9 |
| Main | `PCS.answers` | 1 | 1 | 82 | 73 | -9 |
