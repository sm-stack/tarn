# Stage c-8 compiler fixes and Osaka measurements

> Commands using the old Ziren source directories require the [historical checkout](ziren-sources.md).

**Verification status.** Falcon-512 fast and release and ML-DSA v32
passed full verification and deployed-byte audits. Ziren results below
are execution measurements. Full z-2 verification and audit are deferred
to the smoke check immediately after merging s-1. The leanSPHINCS
certificate replay is partial.

## Measurements

Gas below excludes the transaction base and calldata. Sizes count deployed
runtime including data, excluding creation code. For Ziren the raw size sums
Main and all satellites. The mode 3 decoder is separate. Each row compares
the same input, source and transport across compilers unless specified.

| Workload | Execution before | Execution c-8 | Change | Bytes before → c-8 |
|---|---:|---:|---:|---:|
| Ziren z-2 raw | 11,644,858 | 11,420,977 | −223,881 | 51,891 → 57,489 |
| Ziren c-7 raw | 11,598,892 | 11,679,026 | +80,134 | 51,183 → 56,051 |
| Falcon-512 KAT 16, fast | 1,139,576 | 949,720 | −189,856 | 3,691 → 3,728 |
| Falcon-512 KAT 16, release | 915,209 | 862,806 | −52,403 | 4,800 → 4,889 |
| ML-DSA v32 seed | 1,138,190 | 1,113,140 | −25,050 | 17,671 → 18,306 |
| ML-DSA v32 bad challenge | 1,138,515 | 1,113,457 | −25,058 | same runtime |
| ML-DSA v32 both | 2,276,705 | 2,226,597 | −50,108 | same runtime |
| leanSPHINCS key0_0, warm | 71,322 | 71,294 | −28 | 22,658 → 22,640 |
| leanSPHINCS key0_0, direct | 70,637 | 70,609 | −28 | same runtime |

### Ziren

The z-2 source wins among the Adder builds. It saves 223,881 gas (1.92%)
on the same source and 177,915 (1.53%) against the published c-7 winner.
It still costs 840,922 more than OPSuccinct and 1,378,663 more than f-2c.
Raw deployment costs 1,201,660 more gas than the previous z-2 bundle.
Six identical valid calls recover that difference on execution alone.

I staged the 21 z-2 source files from this checkout and the c-7 files
from `42242e0` with the same manifest and [pinned input (`project.py`)](ziren-sources.md#monolith).
Both used the default release search. The [old measurements](../../benchmarks/ziren/baselines/osaka-z2.json)
are historical. In the [fresh Anvil v1.7.1 Osaka run](../../benchmarks/ziren/baselines/osaka-c8.json),
the top level is z-2 and the key `c-7` means the **c-7 source compiled by c-8**.
The other two builds use cached upstream and hand-partitioned artifacts,
redeployed and remeasured. Both exactly reproduced the historical numbers.

| Source and compiler | Mode | Execution | Transaction | Deployment | Bytes | Contracts | STATICCALLs |
|---|---|---:|---:|---:|---:|---:|---:|
| z-2 before | Raw | 11,644,858 | 14,840,082 | 11,330,684 | 51,891 | 3 | 9 |
| z-2 before | 3 | 11,988,448 | 14,844,668 | 11,617,557 | 52,963 | 4 | 10 |
| z-2 on c-8 | Raw | 11,420,977 | 14,616,201 | 12,532,344 | 57,489 | 3 | 8 |
| z-2 on c-8 | 3 | 11,764,567 | 14,620,787 | 12,819,217 | 58,561 | 4 | 9 |
| c-7 before | Raw | 11,598,892 | 14,794,116 | 11,175,925 | 51,183 | 3 | 9 |
| c-7 before | 3 | 11,942,482 | 14,798,702 | 11,462,798 | 52,255 | 4 | 10 |
| c-7 on c-8 | Raw | 11,679,026 | 14,874,250 | 12,223,413 | 56,051 | 3 | 8 |
| c-7 on c-8 | 3 | 12,022,616 | 14,878,836 | 12,510,286 | 57,123 | 4 | 9 |
| OPSuccinct | Raw | 10,580,055 | 13,775,279 | 144,547,894 | 658,679 | 49 | 57 |
| OPSuccinct | 3 | 10,790,610 | 13,646,830 | 144,547,894 | 658,679 | 49 | 57 |
| f-2c | Raw | 10,042,314 | 13,237,538 | 23,569,414 | 93,447 | 61 | 805 |
| f-2c | 3 | 10,260,778 | 13,116,998 | 23,569,414 | 93,447 | 61 | 805 |

Raw calldata costs 3,174,224 gas for 206,852 bytes. Mode 3 costs 2,835,220
for 181,636 bytes. The 1,072-byte ZeroRuns adapter adds 343,590 execution
gas, making the transaction 4,586 gas more expensive for either Adder build.
The adapter is separate Solidity code outside the theorem. Each of the four
builds returned 1 on both transports. The harness checked the deployed
Adder runtimes, routed calls, forwarded raw bytes and revm execution totals
against receipts. Each Adder build rejected 16 raw and eight mode 3
mutations, for 48 successful negative tests in total. The reference runs covered valid inputs only.

| Raw gas | Copies | Compute | Control | Memory | Calls | Hash |
|---|---:|---:|---:|---:|---:|---:|
| z-2 before | 6,380,069 | 4,040,173 | 673,649 | 325,347 | 5,900 | 219,720 |
| z-2 on c-8 | 6,250,316 | 3,988,268 | 679,179 | 277,694 | 5,800 | 219,720 |
| c-7 before | 6,328,443 | 4,071,587 | 667,287 | 305,955 | 5,900 | 219,720 |
| c-7 on c-8 | 6,340,943 | 4,053,974 | 787,801 | 270,788 | 5,800 | 219,720 |
| OPSuccinct | 5,301,194 | 3,480,250 | 1,133,991 | 330,662 | 118,204 | 215,754 |
| f-2c | 5,682,433 | 3,234,669 | 676,527 | 79,568 | 149,841 | 219,276 |

**The older c-7 source regressed by 80,134 gas (0.69%).** Control rose by
120,514, outweighing the memory and compute savings. The [previous search](multi-contract-c7.md)
selected 27 pairs. The new one tried 10, 13, 21, 36 and 18 and ran the hot
trials on 36. The search does not preserve every earlier candidate. The
gas breakdown identifies where execution changed, without isolating a
single compiler edit as the cause.

| Best valid raw trial at each step | z-2 | c-7 source |
|---|---:|---:|
| Bounded layout | 12,805,801 | 12,851,310 |
| Inlining, 42 / 36 pairs | 11,872,712 | 12,206,295 |
| Hot scheduling | 11,517,177 | 11,753,027 |
| Hot scheduling plus simplification | 11,420,977 | 11,679,026 |

The z-2 inlining trials with 14, 17, 27 and 22 pairs cost 12,121,534,
12,014,022, 11,936,992 and 12,548,260 respectively. The best hot simplified
layout saved 96,200 over the hot unsimplified one. Some candidate cuts
reverted or exhausted gas in simulation. The search discarded those cuts.
Both hot variants cleared layout generation on both sources.

| Runtime bytes | Main | sat_0 | sat_1 |
|---|---:|---:|---:|
| z-2 before | 23,956 | 9,087 | 18,848 |
| z-2 on c-8 | 24,096 | 24,169 | 9,224 |
| c-7 before | 23,367 | 9,004 | 18,812 |
| c-7 on c-8 | 22,526 | 24,292 | 9,233 |

Bounds remain a substantial opportunity. In the final `ziren.ir`, 172 of
198 z-2 MLOADs and 161 of 187 c-7 MLOADs still use the guarded address
multiply. Each has 26 direct additions. Both builds still test 43 of 44
ROM indices. These are static sites, counted by following each MLOAD
operand to its defining operation and reading each ROM test bit. Different
inlining plans change the denominators. The compiler cannot assume an
incoming satellite payload satisfies the caller's length floor.

### Falcon-512

The previously quoted 1,139,576 is the fast build. I rebuilt the release
compiler from an isolated archive of `bb301fb` and ran the unflagged build.
Its first candidate reproduced the published fast number and its winner
used 915,209 gas across the single configured call. A fresh Osaka receipt
for that winner cost 971,845. Comparing the two release builds gives a
5.73% saving. Comparing the two fast builds gives 16.66%. The new release
saves 86,914 gas relative to the new fast build.

`benchmarks/falcon512/Makefile:15–22,34` now runs the complete sequence
separately for `check-fast` and `check-release`. The combined `check` runs
both serially. Release evaluated 14 passing candidates, including a
3,651-byte alternative at 869,846 gas. The selected layout combines
loop motion and four-way grouping (mode 34). It costs 1,238 more bytes
and saves 7,040 gas per KAT 16 relative to that alternative. Against
the prior compiler, fast grew by 37 bytes and release grew by 89 bytes.

| Osaka | KAT 0 | KAT 16 transaction | 100 KATs min / sum / max |
|---|---:|---:|---:|
| Fast | 949,862 | 1,006,356 | 949,018 / 95,132,224 / 954,224 |
| Release | 862,960 | 919,442 | 862,072 / 86,443,505 / 867,402 |

Both builds passed the 100 known-answer vectors, 512 basis and inverse
checks, 512 monomials, format and padding tests, nonzero value, 512
noncanonical keys, 44 adversarial rejections and BETA+1. Each differential
run accepted 1,250 and rejected 3,750 cases. KAT 0, KAT 16 and the two
norm boundary cases also passed source replay and Anvil measurement.
The release build and the fast build prove the same statement (SHA-256
`1aedf142cd2ed088be1e9e5038685fe57d4f86792f4e1eb4acaf4cfd780a1dd4`).

### ML-DSA and leanSPHINCS

The [v32 record](core-isa-e1.md#ml-dsa) pairs 1,138,190 with 1,138,515.
The requested [2,276,747](auto-optimization.md#measured-builds) is an earlier total
of 1,138,211 and 1,138,536 at 17,680 bytes. Against that total c-8 saves
50,150 gas. Against the later build the trade is 635 extra bytes for 50,108
gas over two calls. Anvil returned 1 and 0 respectively, with receipts of
1,440,376 and 1,440,693. Subtracting the intrinsic charges reproduced
both revm profile values.

The ML-DSA heldout directory was absent. I staged the archived v32 project
from `/tmp/adder-dx/e1/bench/v32` in `.context/tmp/c8-mldsa`, redirected
its compiler path, and compared all six Lean files with the f3 v32 snapshot.
For leanSPHINCS I used a copy of `.context/heldout/lean-sphincs/f1b` in
`.context/tmp/c8-sphincs`. The original graph used `--beam 1 --moves 5
--swap 6 --again 0 --shapes 0 --cascade 1 --runs 10000 --hot 1 --turn-jumps 1`.
The direct KAT cost 70,596 and the warm KAT cost 71,281. Forge used Osaka
and solc 0.8.30. The warm numbers are the harness's measured calls.
The two Forge test transaction totals include setup. All 696 comparison
inputs agreed with upstream, including 12 reverts. The upstream runtime
is still smaller and faster on that corpus (11,582 B and mean 59,409 gas
against 22,640 B and 72,080 gas).

## Standard examples

For the low-level examples I compared fresh outputs with the repository's
tracked artifacts. All 20 runtimes are byte-for-byte identical. The
`evmrun diff` comparison with `each` found zero cost increases, zero
decreases and matching outputs and revert behavior on every one of
231,598 calls. Seven cached input graphs differed from fresh exports.
In particular, the cached exp64 graph produced 6,148 bytes with either
compiler. Re-exporting it restored the tracked 6,118 bytes.

The columns apply to both builds. Each gas value is the integer mean
reported for one distinct input group, in the order of the example's
`make diff` commands.

| Example | Calls | Bytes, both | Mean gas by group, both |
|---|---:|---:|---:|
| calldata/sum-build | 5,000 | 73 | 624 |
| calldata/sum | 5,000 | 159 | 439 |
| calldata/horner | 5,000 | 236 | 817 |
| calldata/sum-checked | 20,000 | 231 | 578 / 242 / 37 |
| calldata/horner-checked | 20,000 | 306 | 943 / 368 / 46 |
| calldata/peek | 10,000 | 25 | 61 / 61 |
| exp64/pow | 21,512 | 6,118 | 189 / 2,307 / 2,050 / 5,158 / 49 |
| math/muldiv | 15,000 | 147 | 359 / 147 / 95 |
| math/muldiv-plain | 15,000 | 147 | 359 / 147 / 95 |
| math/words | 15,000 | 96 | 233 / 233 / 233 |
| math/log2 | 5,000 | 109 | 196 |
| math/ints | 15,063 | 60 | 1,765 / 234 / 994 |
| math/checked | 20,011 | 120 | 108 / 148 / 153 / 127 |
| math/gf128 | 10,006 | 608 | 1,291 / 1,291 |
| math/gf128-bits | 5,006 | 2,010 | 4,531 |
| merkle/verify | 5,000 | 242 | 2,134 |
| merkle/verify-checked | 20,000 | 313 | 2,270 / 818 / 43 |
| merkle/pair | 5,000 | 30 | 110 |
| merkle/verify-at | 5,000 | 274 | 2,348 |
| merkle/step-at | 10,000 | 33 | 113 / 113 |

The project examples use all configured cases in manifest order. Values
in the two execution columns are per-call gas. The external ROM adds a
513-byte data contract in both builds.

| Project | Before | c-8 | Bytes before → c-8 |
|---|---:|---:|---:|
| clz | 30 / 30 / 30 | 30 / 30 / 30 | 14 → 14 |
| rom, external | 2,907 / 61 | 2,907 / 61 | 144 → 144 |
| rom, inline | 207 / 61 | 207 / 61 | 614 → 614 |
| highlevel/sum | 479 / 225 | 479 / 225 | 246 → 246 |
| highlevel/merklePath | 381 / 253 / 747 / 1,141 | 381 / 253 / 747 / 1,141 | 343 → 343 |
| highlevel/combinators | 3,493 / 3,493 | 3,481 / 3,481 | 474 → 470 |
| highlevel/baby | 51,965 | 51,197 | 959 → 955 |
| highlevel/refinement | 215 | 169 | 85 → 71 |

## Changes and evidence

The local gas effects below use Osaka opcode prices. The measurement tables
include interactions between passes, layout search and code size. There was
no independent end-to-end ablation of each edit. Adding the local savings
would double-count operations that disappear in other passes.

1. **Loop counts.** `formal/Adder/Simplify.lean:579–627` proves word range
   for a mask if either argument is bounded, for OR/XOR if both are bounded,
   for MOD/ADDMOD/MULMOD with a bounded modulus, and for DIV/SHR with a
   bounded dividend or shifted value. BYTE, LT, EQ and ISZERO give small
   values directly. GT uses LT with reversed arguments. Lean parameters
   can range over all naturals. An arbitrary AND of two such parameters
   cannot certify a word. `formal/Adder/Rewrite.lean:22` already delegates
   to `small`. `AlgebraTest.lean:18–35` covers acceptance of a loop masked
   by 31 and rejection of unbounded variants. This removes the blocker at
   rewrite 161/18. The 56,334 gas difference quoted in the [z-2
   experiment](ziren-parity-z2.md) was between two old candidates.
2. **Stack operands.** `src/codegen/structured.rs:1273–1339,1535–1567`
   runs the pass in single contracts and between call boundaries. It
   moves a copy or literal ahead of a self-contained expression, adjusts
   both moved and crossed DUP depths and retains the decoded instruction
   positions for enclosing expressions. An inaccessible copy, an external
   SWAP or an unknown instruction stops motion. Signed division, remainder,
   both signed and unsigned comparisons, BYTE and SAR are covered. For
   ADDMOD and MULMOD a SWAP2 can reverse the two interchangeable operands,
   keeping the modulus underneath. `src/codegen.rs:342` handles both
   directions of comparison in array turns too. Each eliminated swap saves
   3 gas. The nested case saves 6. Tests at `structured.rs:6665–6721,6984`,
   `codegen.rs:2445` and `AlgebraTest.lean:41–57` check instruction
   boundaries, retained values and operand order. The first full suite
   exposed a 142-byte external ROM layout that executed correctly but
   split the checked copy/reload sequence with a modulus push. The new
   barrier after CODECOPY or EXTCODECOPY restores the 144-byte layout.
   The regression at `AlgebraTest.lean:103–109` rejects the split trace.
3. **Last uses.** `src/codegen.rs:1534–1568,1683–1756` moves available
   last uses before materializing trailing immediates and copies. The full
   permutation remains a fallback. Wide calls compare this plan against
   copying, charging an estimated 2 gas per dead copy for cleanup.
   The three-swap pattern becomes one swap, saving 6 gas with the same
   PUSH. The six-argument regression needs no instructions when all
   arguments are already in position. See `codegen.rs:2480,2596` for the
   boundary between SWAP16 and unreachable depths.
4. **Mutable array addresses.** `src/arrays.rs:709,834–855,1157,1189,1247` follows the
   previous-store operand back to the region root for a store address.
   This lets repeated stores share the entry calculation. Loads retain
   versioned addresses, and the third operand still orders every store.
   A reused dynamic address can avoid another ADD plus its operand setup.
   `arrays.rs:1552,1561` and `formal/Adder/RegionTest.lean:397–407` exercise
   reuse, load freshness, wrong regions, missing bounds and stale versions.
   The first version unnecessarily kept the root live across distinct
   literal stores. Caching actual hits by root and offset while using
   the current base on fixed-address misses recovered 3 gas in binary.
   Unrolling can expose fixed addresses that the original loop lacked.
   `src/project/optimize.rs:76,515–526,560–567,922` compares one more
   layout with static addressing when complete unrolling adds stores.
   This lowered combine from 7,062 to 6,962 over two calls. The first
   attempt before both corrections had used 7,090. The final binary
   winner cost 169 gas after the extra layout trial.
5. **Arithmetic and literal costs.** `src/simplify.rs:162–166,232–236` and
   `formal/Adder/Simplify.lean:672–691,715–721,767–781` fold equality
   with zero in either order and three ISZEROs to one. They save a zero
   push and two ISZEROs respectively. The latter saves 6 gas. ADD followed
   by MOD becomes ADDMOD only when the two inclusive upper bounds sum to
   less than 2²⁵⁶. A wrapped sum has different semantics. ADD plus MOD and
   ADDMOD each cost 8 gas before stack movement, so any gain depends on
   scheduling and subsequent reductions. See `simplify.rs:771` and
   `AlgebraTest.lean:33–39`. `structured.rs:2658,2693,2726,2773,6113`
   weights bounded local turns by the literal trip count when available,
   otherwise by the turn estimate, with saturating multiplication. This
   feeds `codegen.rs:278` and preserves separate object pricing. The
   regression at `structured.rs:6993` picks compact code for one trip
   and PUSH32 for 32 trips, saving 2 gas per execution over PUSH0 NOT.
6. **Object bounds.** `src/bounds.rs:1356–1360,1798–1801` keeps literal
   facts for Main, local allocations and counted loops. The compiler
   withholds the caller's length floor from a potential remote transform
   with a single array input and output and no scalar state. This is
   conservative for eligible functions that ultimately stay local because
   partitioning runs later. No new ABI guard is needed.
   `src/project/optimize.rs:20` enables word and stride bounds in object
   builds. `bounds.rs:1847` checks the same operation in a counted body
   and an externally callable transform.
7. **Placement.** `src/project/split.rs:1362–1377,1440–1467` debits
   headroom in each linked module containing the caller, including
   duplicates. A saturated Main skips the pair. Additional bins can
   cover satellite overflow. Repartitioning and actual linked sizes
   still determine feasibility. `split.rs:775–793,924` marks indirect
   calldata use along call and loop edges. `formal/Adder/Satellite.lean:52–147`
   proves agreement for reachable calls and turns including failure
   propagation. An unrelated earlier calldata reader no longer excludes
   a closed sibling. The budget is an untrusted search heuristic.
   `split.rs:2197,2285` tests capacity and reachability, and
   `SatelliteTest.lean:148–154` checks the semantic eligibility rule.
8. **Hot scheduling.** `split.rs:1743–1745` ranks Main alongside functions.
   `structured.rs:4151–4161,4251,4287–4299` uses a distinct Main sentinel
   and selects up to three distinct counted bodies, innermost first.
   Function frames retain separate trials. Focused turns can try the
   wider beam through 512 operations with a work limit. Long bounded
   turns also try pressure schedules and 15 places at
   `structured.rs:1690,1718,1728`. Object builds start at 14 places.
   The nested-loop test is at `structured.rs:7007`.
9. **Shifted indices.** `src/bounds.rs:509–515,704,1000` and
   `formal/Adder/Facts.lean:661,1016` support the inequality
   `SHL(k,x) ≤ x × 2^k` for literal k below 60. Wrapping can only
   decrease the result. `GenArr.lean:317,365` handles serialization.
   `src/simplify.rs:381` keeps an explicit zero base for the 32-byte
   copy pattern and lets other calldata offsets simplify. See
   `bounds.rs:1976`, `simplify.rs:781` and `FactsTest.lean:425–431`.
10. **Array length reload.** After the rewrite fix both hot z-2 layouts
    failed on satellite 1, at PC 14846 and 16542 respectively. In the
    first trace, turn 57 read ROM but only carried array 139 through.
    The generator renamed its length to an inner array with no exit
    projection. `formal/Adder/GenArr.lean:624,3313–3326` checks use
    per parameter and keeps an inactive length in its caller slot.
    The saved failing layout subsequently elaborated. The small test
    at `AlgebraTest.lean:11–16` distinguishes the array read from the
    array carried through.

### Limits of the spill and ROM experiments

General loop-body spill retention remains disabled at
`src/codegen/structured.rs:1803`. Borrowing an arbitrary transient slot
would require proving the mapping on all incoming paths and the backedge.
The specific length fix above preserves an existing slot across a turn.
Right-aligned ROM loads also remain disabled. The copy proof at
`formal/Adder/Rom.lean:131–153,173–175,230` accounts for the bytes
written. A shorter right-aligned copy can leave dirty high bytes after
a wider read. Removing the trim in `src/codegen.rs:1165` needs a clean
prefix invariant or a separate cleared scratch area. Neither general
change has a checked, regression-free result here.

## Verification and reproduction

I used Lean 4.33.0 with `LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2`.
The four core files match `318f68c` byte for byte. No verifier source changed.
The modified Lean code consists of proof-producing passes, their supporting
lemmas and tests. No new trusted declarations are required.

- `make test` passed 270 active Rust tests (206 + 44 + 20). Cargo skipped
  18 integration tests marked ignored. `make check` explicitly ran three
  of these, `osaka_clz`, `highlevel_frontend` and `osaka_rom`. I did not run
  the other 15 separately.
- `cd formal && lake build` completed all 82 jobs. `lake env leanchecker`
  passed on Adder.Simplify, Satellite, Facts, GenArr, FactsTest,
  SatelliteTest, AlgebraTest and RegionTest.
- The final `make check` passed the opcode comparison, all six suites
  (array, control, do, hash, meaning, straight) and seven example directories
  (calldata, clz, exp64, merkle, highlevel, math, rom). The project
  examples also passed verification, audit and kernel replay. Comparing
  the 15 configured calls across seven projects found no gas increases.
  Two additional inline ROM calls also matched.
- Falcon passed `adder verify`, `adder audit` against the deployed runtime
  and kernel replay on both paths (seven proof modules fast and 11 release).
  Parameters and Adder.GenArr passed separate replays. For each build both
  built-in tamper checks passed and audit rejected truncation and a changed
  byte. The reconstructed old release also passed verification and audit.
- ML-DSA v32 passed `adder verify` and `adder audit .adder/receipt.hex`
  on the Anvil runtime, 45 proof modules, two built-in tamper checks and
  kernel replay. The comparison is limited to the seed and bad challenge.
- The completed Falcon and ML-DSA bytecode audits reported only
  `[propext, Quot.sound]`. I repeated the fast build after the final
  changes and compared all output files with the audited build. They
  were identical.
- leanSPHINCS passed the 696-input comparison, both Forge measurements,
  two bytecode and nine call tamper cases. `ruby audit.rb c8` matched
  the runtime in Base, Cert and all three benchmark copies. This legacy
  graph has no project manifest for `adder audit`. Kernel replay passed
  on Base, TablesA, ApplyA, BStates, States, BChecks, TablesB, ApplyB,
  Rest and Final. The memory guard stopped `sphCheckUpto` at 5,124.6 MiB
  sampled RSS. Upto did **not** complete replay. The remaining source
  and upper proof modules, EndProof, Card and the 51 generated fact
  negatives were not checked to completion. There is no fresh end-to-end
  proof claim for this runtime.
- Ziren passed layout generation, profiling and the Anvil checks above.
  The pre-s-1 sequential `adder verify` for z-2 was stopped during its
  257-module run. Full verification, audit with kernel replay and bundle
  tamper checks are outstanding for both Adder bundles. No final theorem
  dependency list is claimed for either. For the immediate post-s-1 smoke
  check, run the merged compiler's `adder verify` and `adder audit` from
  `.context/tmp/c8-z2`, then run `docs/design/ziren-monolith/tamper.py`
  against that project. Its `.adder/out/` still matches the saved copy
  byte for byte. The c-7 comparison project is in `.context/tmp/c8-c7`.

### Measured runtime SHA-256

| Runtime | SHA-256 of decoded bytes |
|---|---|
| Falcon fast | `67cd0d67a41454f8da8053ae83f84ba385311db18949fb79c01967f009998334` |
| Falcon release | `5b8b506a69e5bfa4ed65767cf61b87c78ef735ade829e790308a6494c0c36d3e` |
| ML-DSA v32 | `41d422406564e0736f0e66cbf0e972c226bd7bfd08e86ed4673d9c7eb7db92c2` |
| leanSPHINCS | `072afd34f1296c4b30ffa46ea2be4719ee101110ea1cbf34c52f29098fe6ea81` |
| z2 Main | `ec24fdd5f54a4a36d715446826ec7c10657beca97a0a376fe1a57a93aca39287` |
| z2 sat_0 | `5d52d10f7cc16b66d63bec0d35df3086f43cf191f2faf0ef871a7e4fa3963b6d` |
| z2 sat_1 | `fa5da483abed4448fe774175c3c2cabeb83bf7d6042c11c71d4a65de29431e5a` |
| c7 Main | `ff589eb3d2d25b3b5432f9686eeece74f73d7c4827cbaeee7ccddcf134bcae85` |
| c7 sat_0 | `63bc6801eed1c5741c8adebdf853a5a74ef7195961b6a9b68327248c8f3069dd` |
| c7 sat_1 | `1fb19c34089340b3893e457fdce27ba0678839a3751311a097cfc26adb566dec` |

## Post-merge Ziren verification

Merge `d6c9039` closed the outstanding z-2 checks above. The merged
release binary verified the preserved c-8 bundle in 990.050 s and audited
it in 310.140 s, both with `-j 4`. Independent kernel replay and both
kernel tamper checks passed with dependencies `[propext, Quot.sound]`.
The isolated bundle test rejected all 12 mutations and substitutions.
All 19 output files retained their SHA-256 hashes, including the three
runtimes measured at 11,420,977 gas. This run skipped build and gas
measurement. The c-7 comparison remains outstanding.

See [proof sizes and memory measurements](../reports/build-speed-s1.md#post-merge-ziren-verification).
