# Automatic layout and frame placement in adder build

Stage c-1 compares release builds against `861b178c0708a189dc1878e1a2497b5e79e2a29d`.
The same Lean files and test inputs went to both compilers. **The early
ML-DSA-44 source saved 385,810 gas (8.96%) over two calls. The tuned
source saved 26,494 (1.15%).** The early source still costs 1,634,284
gas more than the tuned source on these calls. The largest cost of the
extra search was 99.34 seconds on the early project.

## Results on configured calls

These are revm execution gas totals from `adder build` and `adder profile`,
runtime bytes including data, and elapsed seconds reported by the build.
Each arrow runs from 861b178 to c-1. Project builds include Lean export,
candidate compilation, execution and selection. Proof times are separate.
The timings are single observations on a shared Mac with other Lean work
running. Lake caches and concurrent CPU load affect them.

| Project | Gas before → after | Bytes before → after | Build seconds before → after |
| --- | ---: | ---: | ---: |
| ML-DSA-44 v15 | 4,305,407 → 3,919,597 | 10,705 → 10,001 | 113.73 → 213.07 |
| ML-DSA-44 v32 | 2,311,807 → 2,285,313 | 18,775 → 17,878 | 27.79 → 34.96 |
| tests/array/optimization, mix | 15,566 → 12,750 | 202 → 197 | 12.45 → 33.48 |
| tests/array, Arr.window | 224 → 218 | 64 → 61 | 0.65338 → 0.71606 |
| examples/merkle, Merkle.verify | 4,085 → 4,085 | 96 → 96 | 9.98 → 11.11 |
| examples/calldata, Calldata.sum | 694 → 694 | 73 → 73 | 0.90757 → 1.06 |
| examples/math, Math.mulDivPlain | 156 → 156 | 147 → 147 | 0.76436 → 0.74283 |
| examples/exp64, Exp64.pow | 6,487 → 6,487 | 4,701 → 4,701 | 7.35 → 7.61 |

The two verifier tests call the prepared-key entry directly. The fixture
runs two 4 × 8 nested loops (one per test), reads and updates two arrays
at indices 3 and 8 and calls a tuple-returning helper 64 times in total.
Repeat builds of v15 and v32 took 187.33 and 44.29 seconds and reproduced
the runtimes, plans, frame choices, gas models, facts, IR and lowered
graphs byte for byte.

| Call | Gas before | Gas after |
| --- | ---: | ---: |
| v15 seed | 2,152,500 | 1,959,636 |
| v15 bad challenge | 2,152,907 | 1,959,961 |
| v32 seed | 1,155,741 | 1,142,494 |
| v32 bad challenge | 1,156,066 | 1,142,819 |
| mix(7, 11) | 7,783 | 6,375 |
| mix(0, 0) | 7,783 | 6,375 |

On v15, gas attributed to Copies fell from 2,296,788 to 2,094,436,
Memory from 388,187 to 248,337 and Control from 134,824 to 92,524.
On v32 the corresponding changes were 1,254,838 → 1,235,566,
72,625 → 65,631 and 50,964 → 50,964. Copies includes pushes.
The winning runtimes leave 14,575 and 6,698 bytes under EIP-170.
Growth estimates govern which expansions to try. Additional bytes
have no intrinsic value in the measured ranking.

## Independent workload

I replayed the [f-3 corpus](ml-dsa.md) through its direct revm driver
with the same 579-byte address bridge, prepared keys and calls. This
includes bridge execution. The optimizer saw only the two manifest cases.
All four runs agreed with the expected decision on every call. The
archived v32 baseline runtime matched the rebuilt baseline byte for byte.

| Version and decision | Gas before | Gas after | Cheaper | Tied | Dearer |
| --- | ---: | ---: | ---: | ---: | ---: |
| v15 accepted | 2,923,724,844 | 2,611,917,344 | 1,123 | 0 | 0 |
| v15 rejected | 3,227,950,376 | 2,858,093,638 | 1,650 | 200 | 190 |
| v15 total | 6,151,675,220 | 5,470,010,982 | 2,773 | 200 | 190 |
| v32 accepted | 1,512,249,350 | 1,497,372,969 | 1,123 | 0 | 0 |
| v32 rejected | 1,645,527,399 | 1,630,416,487 | 1,643 | 397 | 0 |
| v32 total | 3,157,776,749 | 3,127,789,456 | 2,766 | 397 | 0 |

Every accepted v32 call saved 13,247 gas. The bridge seed moved from
1,167,338 to 1,154,091 on v32 and 2,164,097 to 1,971,233 on v15.
The v15 losses were 102 calls at +24, 77 at +18, six at +15, three at
+12, one at +6 and one at +3 gas. For example, case 155 (`onesSig`)
went from 12,440 to 12,464. Optimizing total gas on a workload does
not guarantee an improvement on every path.

## How selection works

1. **Measure the first passing structured layout.** Count executed
   `JUMPDEST` instructions at linked `FN` entries for each configured
   call, retaining zero counts. Match postorder `BODY` records to the
   `turn` PCs in the gas model. Each completed iteration costs the gas
   from just after its taken test through the next test, including nested
   work. A partial turn ending in a revert is excluded. Scalar plans map
   linked body IDs back through the `B` facts. Array plans already name
   source bodies. Recompute this mapping after re-export.
2. **Spend search work locally.** Rank innermost loops by measured gas,
   breaking ties by source number. Select up to three with positive gas.
   With no profile, prefer deeper bodies. Wide kernels use a beam of
   three and three moves for the wrapper. The two additional combinations
   try a strict last-read beam of 12 and four moves on selected segments
   of 1–512 operations outside tidy joins. The existing scheduler checks
   the work limit between operations. The extra search has a budget of
   3 million layouts per trial and 24 million per layout invocation.
   The ordinary search still competes when a strict trial fails or runs
   out of work. These are deterministic work bounds, with the last
   operation able to cross the threshold. Wall time varies by kernel.
3. **Rematerialize array displacements.** A certified offset of the form
   `ShlBy(5, Num(k))` with a 32-bit index becomes an adjacent push and
   ADD at each eligible address use. The scheduler sees only the base as
   an operand. It cannot spill the immediate. A non-address use keeps
   the original definition. Sizes and dynamic offsets retain their own
   rules. The witness still names both the offset and the addition.
   `GenArr.offsetCut` recognizes PUSH0 before ADD on a known base.
   The existing `Region.literalOffOk` checks the literal.
4. **Price one source expansion plan.** Reserve 512 bytes and use
   `max(0, 24,576 − 512 − baseline_bytes)` for estimated growth.
   Arithmetic, bitwise, shift, byte extraction and calldata leaves can
   return multiple words. The linked cascade planner identifies repeated
   calls that land in hash inputs and accounts for expanded children.
   The source planner rejects arrays, stops, required checks and loop
   bodies, and caps additional nodes at 2,048 including nested copies.
   It ranks by estimated gas saved per byte across all sites of a frame.
   Each measured entry gets a 24-gas call estimate plus three per
   result and per extra direct parameter use. Literals cost their push
   length, parameters cost zero bytes and other nodes cost four bytes
   in the estimate. Cold frames get no budget. Without measurements,
   the static estimate uses eight turns per depth and can select only
   deeper sites with a depth suffix.
5. **Compete on actual output.** Re-export with `adder.inlineFrames`.
   Keep the original source form in contention. Reject empty runtimes,
   runtimes over 24,576 bytes and results that fail any manifest case.
   Rank by summed revm gas then runtime length. With no test cases use
   the static price. Development builds with `--fast` skip profiling,
   expansion and the deployment portfolio.

On the v15 initial build, 11,739 bytes left an expansion budget of
12,325. The six entry counts were `little` 66, `padded` 34, `moveBit`
202, `reduce5` 2,048, `dot` 2,048 and `barrett` 2,560. All six fit.
The old plan selected `dot@1,barrett@2`. The v32 export had no shared
frames. For mix, the fast layout used 235 bytes, leaving a budget of
23,829. Its inner loop accounted for 17,438 of the outer loop's 18,494
gas, so only the inner body received the extra search.

## Winning and losing trials

These are all passing candidates on the three bounded projects. The
second development layout (1) runs only if the first one fails. Export
uses the original frames. Planned uses the expansion above. Seconds
cover one candidate process through execution of its tests, rounded to
milliseconds. The total build also includes export and profiling.

| Trial | Changes on top of the bounded wrapper |
| --- | --- |
| 0 | Fast development layout, beam 1, one move, no hot search |
| 2 | Hot search, align turns and fuse count |
| 3 | Hot search, pin, stride bounds, lanes, lazy mod and cascade |
| 4 | Trial 2 plus stride bounds, deep operands, literal turns, immediate offsets and selected strict search |
| 5 | Trial 4 plus pin, lanes, lazy mod and cascade |

Bounded projects already enable deep operands. The unbounded portfolio
keeps individual trials and adds the same two combinations where loops,
frames or arrays warrant them.

| Project | Form and trial | Gas | Bytes | Seconds |
| --- | --- | ---: | ---: | ---: |
| v15 | Export-0 | 5,260,204 | 11,739 | 4.394 |
| v15 | Export-2 | 4,502,527 | 10,577 | 31.229 |
| v15 | Export-3 | 4,502,733 | 10,578 | 21.521 |
| v15 | Export-4 | 4,192,099 | 9,583 | 23.784 |
| v15 | Export-5 | 4,192,105 | 9,584 | 26.383 |
| v15 | Planned-0 | 5,044,765 | 12,290 | 4.630 |
| v15 | Planned-2 | 4,235,999 | 10,850 | 30.333 |
| v15 | Planned-3 | 4,236,233 | 10,853 | 16.797 |
| v15 | **Planned-4** | 3,919,597 | 10,001 | 21.162 |
| v15 | Planned-5 | 3,919,603 | 10,002 | 20.092 |
| v32 | Export-0 | 2,849,183 | 20,283 | 7.829 |
| v32 | Export-2 | 2,311,807 | 18,775 | 6.684 |
| v32 | Export-3 | 2,312,507 | 18,689 | 5.225 |
| v32 | Export-4 | 2,285,419 | 17,967 | 7.440 |
| v32 | **Export-5** | 2,285,313 | 17,878 | 7.573 |
| mix | Export-0 | 19,038 | 235 | 9.736 |
| mix | Export-2 | 15,566 | 202 | 1.634 |
| mix | Export-3 | 15,566 | 202 | 1.408 |
| mix | Export-4 | 14,862 | 210 | 1.162 |
| mix | Export-5 | 14,862 | 210 | 1.117 |
| mix | Planned-0 | 15,710 | 215 | 11.561 |
| mix | Planned-2 | 13,454 | 189 | 1.783 |
| mix | Planned-3 | 13,454 | 189 | 1.299 |
| mix | **Planned-4** | 12,750 | 197 | 1.178 |
| mix | Planned-5 | 12,750 | 197 | 1.231 |

The 9,583-byte v15 trial lost on execution gas. Adding cascade and
pinning to the expanded winner cost six gas and one byte. On v32 the
same combination saved 106 gas and 89 bytes. On mix the two expanded
combinations tied. The original order wins an exact tie.

The built-in projects also had losing trials. Window's fast build cost
245 gas at 71 bytes and the seven older deployment trials cost 224 at
64 bytes. Both new trials cost 218 at 61 bytes. On pow seven layouts
cost 6,547 at 4,727 bytes before cascade won. On mulDivPlain the
development retry cost 156 at 149 bytes and the ordinary wide search
cost 159 at 147 bytes. Merkle and sum tied across all ten passing
layouts.

## Removing one optimization at a time

I replayed the winning candidate on its exported graph with one option
removed per run. Each full replay matched the selected bytes. Each
variant returned the expected results on both manifest tests. Times
here cover the compiler subprocess alone. The proof results below
apply to the selected runtimes.

| Source | Option removed | Gas | Bytes | Seconds |
| --- | --- | ---: | ---: | ---: |
| v15 Planned-4 | None | 3,919,597 | 10,001 | 21.07 |
| v15 Planned-4 | Immediate offsets | 4,219,103 | 10,986 | 28.91 |
| v15 Planned-4 | Selected strict search | 3,919,597 | 10,001 | 19.09 |
| v15 Planned-4 | Literal turns | 3,918,545 | 9,996 | 20.26 |
| v32 Export-5 | None | 2,285,313 | 17,878 | 7.42 |
| v32 Export-5 | Immediate offsets | 2,288,469 | 18,652 | 7.70 |
| v32 Export-5 | Selected strict search | 2,308,545 | 17,912 | 6.69 |
| v32 Export-5 | Literal turns | 2,285,313 | 17,878 | 7.35 |

On v15, immediate offsets saved 299,506 gas. Across the two calls,
MLOAD executions fell from 76,683 to 48,075 and MSTORE executions
from 45,398 to 33,110. Strict search on bodies 23, 14 and 17 tied.
On v32, strict search on bodies 16, 24 and 22 saved 23,232 gas.
These are local comparisons and the effects can interact.

Disabling literal turns while keeping immediate offsets found a v15
layout 1,052 gas cheaper and five bytes smaller. The bounded portfolio
tries two new combinations per graph and misses that variant. Searching
that additional combination would cost about 20 seconds on the expanded
graph alone. On v32 the two variants produced identical bytes.

## Reproduction and checks

Use release binaries from the two revisions. Set `LEAN_NUM_THREADS=2`
and `CHECK_JOBS=2`. Run `adder build`, `adder profile` and `adder verify`
from the project directory. Set `ADDER_BUILD_TRACE=1` for per-trial
times, gas, frame counts, loop totals and selection. The trace only
reports candidates that passed the size and test filters. Use
`adder audit .adder/out/mldsa.hex` to compare the supplied runtime
with the proof and replay its dependencies.

* The private f-3 snapshots are the six Lean files in each local
  `/tmp/adder-dx/f3/{v15,v32}` directory. I checked the source copies
  byte for byte. SHA-256 of the concatenated files in filename order
  is `3b4840abe44e560c99e80fcc003a5e8afb5751cbf7de8fc144d7214947ef6f41`
  for v15 and `4f67d83df9d320a572e8e391f8a16fd5152df26169135267321c35d2ae0ff9f2`
  for v32. Both use the held-out project manifest with only the local
  dependency path adjusted, 200 runs, bounded layout and proof split
  of 16. Use the f-3 `direct` driver in Adder mode with the runtime
  decoded into `vectors/deployed.bin` for the bridged comparison.
* For mix, run in `tests/array/optimization`. Both sides use the same
  bounded manifest. A preliminary default baseline attempt was
  stopped during layout and has no completed timing. With the
  `bounded_layout` line omitted, c-1 also built and verified the same
  source in the default configuration. The build took 88.65 seconds
  across 20 passing candidates and selected 12,534 gas at 256 bytes.
* For each built-in project, copy the defining file unchanged to
  `src/Main.lean`, set the qualified entry as in the table, use one
  manifest test and warm the Lean export once. Window uses
  `Arr/Functions.lean` with selector `d37837b6` and words 7, 11, 13, 3.
  Pow and mulDivPlain use 7, 11, 13 with selectors `fc58222a` and
  `aa9a0912`. For verify and sum use the ninth row of the example's
  `out/paths.txt` and `out/sum.txt` respectively, with selectors
  `5a9a49c7` and `0194db8e`. The first column supplies the ABI words.
  The four example projects chose byte-identical runtimes across
  revisions. The new window runtime passed its own region proof.
* As a separate control, export each original graph once with
  `lake env lean --run Export.lean <name>` in its formal directory,
  run `adder lean <graph> <dir> <name>` with default options and
  price the same inputs with `evmrun gas`. The math control uses
  `words` with selector `72b1d380` and 7, 11, 13. All emitted files
  matched byte for byte. These timings exclude graph export.

| Low-level control | Gas on both | Bytes on both | Seconds before → after |
| --- | ---: | ---: | ---: |
| verify | 4,085 | 96 | 6.35 → 7.01 |
| sum | 694 | 73 | 0.26 → 0.28 |
| words | 233 | 96 | 0.25 → 0.26 |
| pow | 5,877 | 6,505 | 1.47 → 1.58 |
| window | 224 | 64 | 0.27 → 0.28 |

The early verifier passed 63 proof modules in 211.04 s. The tuned
verifier passed 45 modules in 212.28 s and audit in 150.31 s, including
kernel replay, two tamper checks and comparison with the supplied
runtime. The theorem relates the code to the Lean entry for every
modeled call. It excludes the separate bridge. Both proofs report
only `propext` and `Quot.sound`. Runtime SHA-256 values are
`cf20f10bb2957078a26cc9e967c646bdfe6da171f90d1910b3ea118e0bc26106`
(v15) and
`0fd4fbcb8cffd57a18f778732cd883121180ec534112508192af4c63abd8e11a`
(v32). The only Lean compiler edit is in the witness generator.
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` are unchanged.

`make test` passed 192 tests. I ran the Lake integration test separately
with `cargo test --release --test project -- --ignored --nocapture`.
All 13 project fixtures passed. `make check` passed the six test
directories and four examples, including the new mix verification.

## Stage c-2 (P1)

Against `af3eeb1`, the same two prepared-key calls saved **431,836 gas
(11.02%) on v15** and **8,566 (0.375%) on v32**. Folding fixed addresses alone
saved 304,878 gas on v15. The remaining gap between the
two sources is 1,211,014 gas. The four example runtimes stayed byte-identical.

### Measured builds

Arrows run from c-1 to c-2. A single value means both builds matched.
Gas is the revm sum across the configured calls. Copies includes pushes.
Bytes include data. Build seconds include Lean export, search and pricing,
with separate proof times below. Both sides used fresh project directories
for ML-DSA and mix and a warm export for the other five. Times are single
observations on a shared Mac with concurrent jobs.

| Project | Gas | Copies | Memory | Control | Bytes | Build seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| v15 | 3,919,597 → 3,487,761 | 2,094,436 → 1,843,266 | 248,337 → 244,123 | 92,524 | 10,001 → 9,507 | 193.77 → 295.00 |
| v32 | 2,285,313 → 2,276,747 | 1,235,566 → 1,227,492 | 65,631 → 65,565 | 50,964 | 17,878 → 17,680 | 41.56 → 60.28 |
| mix | 12,750 → 9,736 | 6,356 → 4,902 | 1,692 | 1,076 | 197 → 172 | 28.40 → 38.41 |
| Arr.window | 218 → 195 | 117 → 103 | 18 | 0 | 61 → 54 | 0.69891 → 0.84745 |
| Merkle.verify | 4,085 | 1,462 | 306 | 415 | 96 | 10.57 → 13.37 |
| Calldata.sum | 694 | 345 | 6 | 175 | 73 | 0.94439 → 1.28 |
| Math.mulDivPlain | 156 | 74 | 6 | 31 | 147 | 0.70666 → 0.85483 |
| Exp64.pow | 6,487 | 2,720 | 6 | 1,891 | 4,701 | 6.86 → 7.80 |

The seed and bad challenge cost 1,743,718 and 1,744,043 gas on v15,
1,138,211 and 1,138,536 on v32. Each mix call cost 4,868 gas.

### What changed

* **Bounds.** `maskVar` bounds AND by either operand. For example,
  `k + (k &&& (128 - width)) ≤ 2*k` puts the index below 256 when
  `k < 128`. `divUp` bounds unsigned division by its dividend, including
  division by zero. Lean checks the operator, operand identities and
  graph order before admitting the fact.
* **Addresses.** For a proven literal index in a fixed prefix of regions,
  emit `PUSH(base + 32*k)` with `MLOAD` or `MSTORE`. The store still
  consumes its value. A dynamic capacity ends the prefix. Heap payloads
  and parameters with conflicting caller layouts keep ordinary addressing.
  `litEntry_ok` requires the physical base equality proved from earlier
  capacities. The subsequent memory step still checks the region and bound.
* **Stack layout.** Schedule arithmetic with reads, including fused
  literal loads. Writes, calls, hashes and implicit spill loads split runs.
  Rematerialize cheap values across gaps of at least 12 instructions,
  never loads. Selected hot segments of 49–512 operations get an extra
  trial with a million work units. Loop alignment prices the incoming
  shuffle once plus body cost times the literal count (otherwise eight).
  It tries up to six deeper swaps, checking a 500,000-unit budget between
  trials. Dominating spills can stay in the reserved window beside the
  constant pool through tests and loop boundaries. Uses reload on demand.
  Arm-local spills and overflow still return to the stack.

### Selection and ablations

The two new combinations compete with all earlier candidates on measured
gas, then bytes. In the bounded search, trials 6 and 7 extend 4 and 5
respectively. Trial 7 includes cascade. Times below are per candidate
from the build trace. The smaller v15 Export-6 lost by 308,003 gas.

| Trial | Gas | Bytes | Seconds |
| --- | ---: | ---: | ---: |
| v15 Export-6 | 3,795,764 | 9,097 | 23.57 |
| v15 Export-7 | 3,795,770 | 9,098 | 24.17 |
| v15 Planned-6 | 3,487,761 | 9,507 | 24.30 |
| v15 Planned-7 | 3,487,767 | 9,508 | 25.56 |
| v32 Export-6 | 2,276,859 | 17,770 | 8.96 |
| v32 Export-7 | 2,276,747 | 17,680 | 9.44 |
| mix Export-6 | 11,728 | 187 | 0.89 |
| mix Export-7 | 11,728 | 187 | 0.89 |
| mix Planned-6 | 9,736 | 172 | 1.04 |
| mix Planned-7 | 9,736 | 172 | 1.07 |

The following runs fix the c-1 winning graph and search settings.
Each cell gives **gas / bytes / seconds** for one compiler invocation,
excluding graph export and revm execution. “Both” enables bounds and
static addressing. The three “Both +” rows each start from that pair.

| Enabled | v15 Planned | v32 Export |
| --- | ---: | ---: |
| c-1 settings | 3,919,597 / 10,001 / 19.59 | 2,285,313 / 17,878 / 7.38 |
| Bounds | 3,817,197 / 9,987 / 21.36 | 2,285,313 / 17,878 / 8.04 |
| Static addresses | 3,614,719 / 9,554 / 20.05 | 2,284,189 / 17,698 / 8.12 |
| Both | 3,512,319 / 9,540 / 20.33 | 2,284,189 / 17,698 / 7.91 |
| Both + read scheduling | 3,487,947 / 9,513 / 21.80 | 2,276,765 / 17,682 / 8.34 |
| Both + entry cost | 3,512,121 / 9,532 / 26.96 | 2,284,171 / 17,696 / 11.27 |
| Both + parking | 3,512,319 / 9,540 / 22.29 | 2,284,189 / 17,698 / 10.52 |
| All except parking | 3,487,761 / 9,507 / 24.51 | 2,276,747 / 17,680 / 9.48 |
| All | 3,487,761 / 9,507 / 28.51 | 2,276,747 / 17,680 / 11.55 |

Disabling parking reproduced both full runtimes byte for byte. Most of
the remaining benefit came from scheduling across reads. The entry
estimate saved another 186 gas on v15 and 18 on v32 over the read trial.

### Verification and independent replay

Both winners passed `adder verify` and `adder audit`, including kernel
replay, two tamper checks each and byte equality with the supplied code.
Only `propext` and `Quot.sound` appeared in the dependency reports.
The proof runs preceded a spill helper extraction and a fix for
recognizing cascade when more flags follow it. The final release
reproduced the checked runtime, facts, plan, lowered graph, frames and
rewrite byte for byte. The generated proofs use
`litEntry_ok` 387 times on v15 and 71 times on v32. The four core files
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` have zero diff.

| Source | Modules | Verify s | Audit s | Runtime SHA-256 |
| --- | ---: | ---: | ---: | --- |
| v15 | 65 | 211.53 | 190.83 | `9780f697ac813c9e7d680fad6e984677d30930c49f38a6fa090a997b9fd0ed1d` |
| v32 | 45 | 199.46 | 156.40 | `614bfa1ba40a4fb63866f7b4a675c6ca2394451bcb6aa3358d5492e5ff02d8bb` |

All 3,163 decisions matched per revision and source. All 1,123 accepted
calls were cheaper for each source. The independent f-3 replay includes
the same address bridge as c-1. The theorem covers the prepared-key
entry and excludes the bridge.

| Source | Corpus gas c-1 → c-2 | Cheaper | Tied | Costlier |
| --- | ---: | ---: | ---: | ---: |
| v15 | 5,470,010,982 → 4,772,815,177 | 2,963 | 200 | 0 |
| v32 | 3,127,789,456 → 3,118,081,560 | 2,504 | 659 | 0 |

The Rust suite passed 199 tests. All 13 Lake smoke projects, six test
directories and four examples passed. The selected mix and window
runtimes also passed their region proofs.

### Reproduction

Use the c-1 input recipe above, including the same six-file hashes,
manifests, selectors, calls and 200 runs. Build on each revision with
the corresponding release binary. The private f-3 sources, vectors and
driver stay outside the repository.

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
(cd "$project" && ADDER_BUILD_TRACE=1 adder build && adder profile)

# For each ML-DSA winner, in an isolated f-3 replay directory
(cd "$project" && adder verify && adder audit .adder/out/mldsa.hex)
xxd -r -p "$project/.adder/out/mldsa.hex" > "$replay/vectors/deployed.bin"
(cd "$replay" && /tmp/adder-dx/f3/direct adder > results.tsv)

# On c-2
make test
cargo test --release --test project -- --ignored --nocapture
make check
```

For a single ablation, run this Bash command in the project with
`version=v15` or `version=v32`. Set `extra` to the flags for that row
and `out` to a fresh directory name. Price both manifest cases with
the selector followed by the concatenated 32-byte argument words in hex.

```bash
graph=Planned
opts=(--hot-body 23 --hot-body 14 --hot-body 17)
if [[ $version == v32 ]]; then
  graph=Export
  opts=(--hot-body 16 --hot-body 24 --hot-body 22 --pin 1 --lanes 1 --lazy-mod 1 --cascade 1)
fi
extra=(--word-bounds 1 --static-entries 1 --read-schedule 1 --entry-cost 1 --keep-spills 1)
/usr/bin/time -p adder __candidate ".adder/$graph.graph" "$out" \
  --runs 200 --turns 8 --hot 1 --stride-bounds 1 --align-turns 1 --fuse-count 1 \
  --deep-operands 1 --literal-turns 1 --immediate-offsets 1 "${opts[@]}" \
  --bounded-joins 1 --places 32 --shapes 0 --beam 3 --moves 3 --swap 6 --again 0 "${extra[@]}"
evmrun call "$out/code.hex" "$calldata"
```

## Stage c-3 (P2)

Moving layer arithmetic outside the 128-turn NTT and INTT loops saved
**94,590 gas (2.71%) for 24 extra bytes** on clean v15. Four-way unrolling
saved **896 gas (9.20%)** on `mix`. Tuned v32 kept its exact c-2 runtime.
All eight projects used unchanged Lean sources. Both ML-DSA source
digests match c-1. The extra search roughly doubled v15 build time and
increased v32 build time by a factor of 2.74.

### Cumulative results

Each stage shows total revm gas for two prepared-key calls / runtime
bytes including data. Savings are relative to `861b178`.

| Source | `861b178` | c-1 · `af3eeb1` | c-2 · `d82cba5` | c-3 | Saved |
| --- | ---: | ---: | ---: | ---: | ---: |
| v15 | 4,305,407 / 10,705 | 3,919,597 / 10,001 | 3,487,761 / 9,507 | 3,393,171 / 9,531 | 21.19% |
| v32 | 2,311,807 / 18,775 | 2,285,313 / 17,878 | 2,276,747 / 17,680 | 2,276,747 / 17,680 | 1.52% |

### Measured builds

Arrows run from `d82cba5` to c-3. A single number means the measurements
matched. The Copies category includes PUSH instructions. Times cover
export, search and pricing for one release build per revision with warm
exports in separate project copies. Concurrent jobs affect wall times.

| Project | Gas | Copies | Memory | Control | Bytes | Build seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| v15 | 3,487,761 → 3,393,171 | 1,843,266 → 1,795,722 | 244,123 | 92,524 | 9,507 → 9,531 | 299.84 → 612.49 |
| v32 | 2,276,747 | 1,227,492 | 65,565 | 50,964 | 17,680 | 52.95 → 144.83 |
| mix | 9,736 → 8,840 | 4,902 → 4,678 | 1,692 | 1,076 → 500 | 172 → 334 | 30.36 → 53.65 |
| Arr.window | 195 | 103 | 18 | 0 | 54 | 0.77679 → 0.91205 |
| Merkle.verify | 4,085 | 1,462 | 306 | 415 | 96 | 11.78 → 11.75 |
| Calldata.sum | 694 | 345 | 6 | 175 | 73 | 1.12 |
| Math.mulDivPlain | 156 | 74 | 6 | 31 | 147 | 0.72288 → 0.81957 |
| Exp64.pow | 6,487 | 2,720 | 6 | 1,891 | 4,701 | 7.54 → 6.97 |

The clean seed and bad challenge cost 1,696,424 and 1,696,747 gas.
The NTT inner loop fell from 653,312 to 616,448 gas and the INTT inner
loop from 645,120 to 585,728, each across 2,048 iterations. The outer
loops now compute terms such as `7 - layer`, `128 - width` and
`1 <<< layer` once per layer. Twiddle indices that still depend on the
butterfly number remain dynamic.

### Candidate selection

Full expansion fit v15 but cost 1,691,517 more gas than c-2. The winner
left 15,045 bytes free. Each trial starts from the cheapest measured
combined layout for that graph, or a hot layout for straight-line word
code. The planner keeps the old candidates and rejects P2 trials above
24,064 linked bytes, reserving 512 bytes below EIP-170. The table shows
gas / bytes for each trial on the winning graph.

| Trial | v15 Planned | v32 Export | mix Planned |
| --- | ---: | ---: | ---: |
| Full expansion | 5,179,278 / 16,137 | 2,293,235 / 17,819 | 22,842 / 658 |
| Groups of two | 3,587,779 / 9,963 | 2,291,745 / 19,884 | 9,160 / 227 |
| Groups of four | 3,510,467 / 10,803 | 2,284,417 / 19,088 | 8,840 / 334 |
| Invariant motion | 3,393,171 / 9,531 | No eligible site | No eligible site |
| Forwarding | 3,607,363 / 9,856 | 2,276,813 / 17,687 | 9,800 / 170 |
| Word and ROM reductions | 3,487,427 / 9,503 | 2,296,705 / 17,824 | 9,736 / 172 |

* Full unrolling substitutes the whole word and array state at each
  eligible site, including calls to nested bodies. Other loops, tables
  and enclosing requirements can remain. The pass limits trips to 2–8,
  transitive body weight to 128 and expansion to 768 estimated nodes
  or the available bytes divided by six, whichever is smaller.
* Partial unrolling groups two or four turns in a hot leaf with a
  unique caller, at most 384 extra estimated nodes per site and no
  remainder. The old countdown is `remaining * k - offset`. Hoisting
  carries up to four pure expressions or literal-table reads into an
  array-result loop with unchanged word arguments. These body changes
  target the three hottest leaves. An early exit or requirement in the
  transformed body rules out these edits.
* After expansion the word pass folds literal operations and ROM reads.
  It changes multiplication and division by powers of two into shifts
  with a checked exponent below 256, preserving index products used by
  bounds proofs. Dynamic reads from small constant tables use one to four packed words,
  selection, shifts and masks in ordinary IR. The checker replays every
  in-range entry and requires an upper bound or an explicit zero
  fallback, including when the scaled shift would wrap.
* Forwarding follows at most 32 stores after sharing. It requires a
  proved in-range read and stops at an unknown alias. A one-gas
  JUMPDEST lets the region proof relabel the stored word without a
  memory load. Keeping that word live can increase stack traffic.
  The forwarding trial lost on both verifiers.

### Proof and replay

The expansion witness records the changed units and one state per
unrolled turn. `Simplify.unrollLoop` composes one-turn equations.
Grouping and invariant motion use induction on the remaining turns.
The generator compares open terms with abstract word operations and
array reads and writes, then specializes the equations to the real
evaluator. This keeps symbolic arithmetic out of kernel conversion.
The proof checks every caller of a changed body and composes with the
usual graph map. Forwarding separately requires `Within` at the read.

Both winners passed `adder verify` and `adder audit` with byte equality,
two tamper checks, kernel replay and only `propext` and `Quot.sound`.
The four core files `Lang`, `Plain`, `Evm` and `Check` have zero diff.

| Source | Modules | Verify s | Audit s | Runtime SHA-256 |
| --- | ---: | ---: | ---: | --- |
| v15 | 69 | 212.39 | 194.25 | `f41712f28cf209ea95598324009ba3b46c8d3be57411cfeda7c3515840bb097e` |
| v32 | 45 | 216.86 | 142.45 | `614bfa1ba40a4fb63866f7b4a675c6ca2394451bcb6aa3358d5492e5ff02d8bb` |

The timed compiler lacked one final fix that preserves the region plan
when packing removes the last memory operation. With the fix, both
winning settings reproduced the audited runtime, facts, plan, IR, lowered
graph, gas file and rewrite byte for byte. The other six runtimes also
matched.

All decisions matched on the same private f-3 replay with its address
bridge. The theorem covers the prepared-key entry. All 1,123 accepted
v15 calls saved gas. No call cost more on either source.

| Source | Corpus gas c-2 → c-3 | Cheaper | Tied | Costlier |
| --- | ---: | ---: | ---: | ---: |
| v15 | 4,772,815,177 → 4,666,772,023 | 2,963 | 200 | 0 |
| v32 | 3,118,081,560 → 3,118,081,560 | 0 | 3,163 | 0 |

All 207 Rust tests, 13 Lake integration projects and `make check` passed.
`make -C tests/array variants` forces each edit, kernel-checks the result
and executes it. The selected `mix` and `Arr.window` proofs passed too.

Packing `tariff` with `--reduce-words 1` and default layout cut mean gas
from 93 to 81 and size from 52 to 43 bytes. Both versions matched Solidity
on 5,000 inputs. A separate four-word table passed a bytecode proof and
11 boundary calls, including a wrapping shift offset.

An early proof prototype expanded symbolic arithmetic during conversion.
The 8 GiB monitor stopped two runs. Abstracting the operations let Lean
check the seven-site v15 expansion theorem in 134 s with a peak process
RSS of 2,404 MiB. This trial lost on gas and its bytecode was discarded.

### Reproduction

Repeat the c-2 recipe on both revisions with `LEAN_NUM_THREADS=3`,
`CHECK_JOBS=2` and `CARGO_BUILD_JOBS=2`. Use `ADDER_BUILD_TRACE=1`
for candidate prices. To reproduce a single trial, append
`--expand N --budget B` to the c-2 ablation command with all five P1
flags. Use 1 for full expansion, 2 or 4 for grouping and 3 for motion.
The v15 and v32 byte budgets were 14,557 and 6,384. For independent
forwarding and word trials append `--forward 1` or `--reduce-words 1`.

## Ziren CompactShrink after the c-1 through c-3 merge

The [Osaka fixture](ziren-compact-verifier.md) saved **336,305 gas per
verification** with two different layouts and the same Lean sources.
The table separates the pinned fast replay from the two-module experiment.
All three use the same proof, solc 0.8.30, Osaka transaction cap and
ordinary contract size checks. Deployment includes the 34 auxiliaries.
Runtime size sums the 58 Adder modules.

| Build | Raw tx gas | Zero tx gas | Deployment gas | Runtime bytes |
| --- | ---: | ---: | ---: | ---: |
| 9ccb741 published baseline | 13,573,843 | 13,453,303 | 23,574,708 | 56,422 |
| 287c2e6 pinned replay | 13,573,843 | 13,453,303 | 23,574,708 | 56,422 |
| 287c2e6 with two selected layouts | 13,237,538 | 13,116,998 | 23,569,414 | 56,394 |

Raw and zero ABI inputs stayed at 206,852 and 181,636 bytes. Execution
gas fell from 10,378,619 to 10,042,314 and from 10,597,083 to 10,260,778.
The raw trace attributes the entire change to two calls.

| Module | Call gas before → after | Runtime bytes before → after |
| --- | ---: | ---: |
| binding | 536,729 → 412,246 | 5,151 → 5,209 |
| rounds | 1,804,857 → 1,593,035 | 2,301 → 2,215 |

### Reproduction and scope

The isolated release build at 287c2e6 includes cbb23ea. The source
closure passed `project.py check`. Recompiling the existing Lean exports
with the fast layout settings, including the four documented rewrite
exceptions, reproduced all 58 hashes in `ziren-compact/modules.txt`.
Fast builds skip the measured search. For the experiment, two fresh
exports used the raw call frames from Anvil as revm cases. The search
was time-limited. These results describe selected candidates, with no
claim of an exhaustive search or of a gain attributable to one pass.

To reproduce the two layouts from those projects, use the merged binary
in each generated `.adder` directory with the original frame choices.
Keep the original `--simplify 0` exception for binding. A faster trial
with simplification enabled failed rewrite replay and was discarded.

```sh
adder lean Export.graph out binding --runs 200 --turns 8 --hot 1 --pin 1 \
  --simplify 0 --shapes 0 --beam 3 --moves 3 --swap 6 --again 0
adder lean Export.graph out rounds --runs 200 --turns 8 --hot 0 \
  --shapes 0 --beam 3 --moves 3 --swap 6 --again 0
```

Both changed runtimes passed `adder verify` and `adder audit`, with
kernel replay, two tamper checks and only `[propext, Quot.sound]`.
The other 56 matched their existing certified bytes. The experiment used
a separate manifest and regenerated creation wrappers as in `replay.sh`.
The two replacement SHA-256 values are

```text
binding e1d169fee94183fbbeb3dd3467c303a884d0f0860b5b99490d4d3b377dbb1a94
rounds d1911ff67d7b4968fb8621b7c06ced573ea11afeb84e91e9a18f3a8307fc3e7a
```

The table uses fresh-node deployment order. Measuring stock first on the
same node changed the addresses and deployment gas to 23,574,876 /
23,574,852 for the pinned replay and 23,569,570 / 23,569,546 for the
experiment. Verification gas stayed identical across deployment orders.
The stock-first comparisons agreed on 435 raw and 439 zero cases, passed
804 direct frames, refused 1,608 length changes and passed both Foundry
fork tests. The proofs cover individual runtimes. Composition and
equivalence to the upstream verifier remain outside these theorems.

## Stage c-4 (Bet A)

Motion followed by groups of four saved **44,032 gas (1.30%)** across
the two clean ML-DSA-44 cases relative to c-3 (`cbb23ea`). It added
1,218 bytes. The two calls cost 1,674,408 and 1,674,731 gas. Tuned v32
and the six smaller projects kept their c-3 bytecode.

### What the checker sees

For a shared body, the first visit proposes invariants, including a
ceiling at the largest small literal seen for each unchanged argument.
Every entry must prove its own substitution, including nonliteral
arguments. Each turn must preserve it. Failure drops that hypothesis
and triggers another traversal so earlier callers and their dependents
get fresh certificates. Each retry strictly decreases the total number
of retained shared hypotheses. This keeps unrelated access proofs
intact. Static addressing requires the same fixed location at every
reachable site. An uncalled copy of the old parent left for proof
replay no longer prevents using that location.

Grouping requires `count*k = n`. In a live group, `1 ≤ r ≤ count`
and `k*r ≤ n` give
`1 ≤ k*r-d ≤ n` for `0 ≤ d < k`. The new Lean rule `mulDown` requires
a literal factor, earlier operands and a linear proof of
`k*r + 1 ≤ 2^256` before identifying the lower bound of the EVM
product. The subtraction proofs exclude underflow. Multiplying the
positivity evidence by the stride proves the last lane is in range for
`stride*(n-(k*r-d)) + lane`. The tests cover forward and reverse loads
and stores, a short array, `d = k`, a shared index equal to the
length, and missing or overflowing multiplication evidence.

The planner tries at most one composition per graph. Both motion and
grouping must independently beat the same seed on measured gas.
It chooses the cheaper grouping and applies motion first. The passes
share the 768-node allowance and keep the 384-node grouping cap per
site, with a final limit of 24,064 linked bytes. Lean replays the two
witnesses on successive kernels and composes the equalities. Once a
bounded build has a profile, independent base layouts run two at a
time in separate directories. Selection and tie-breaking retain the
original order. Trial times therefore overlap.

### Release measurements

Both six-file Lean snapshots matched their c-1 hashes and the archived
c-3 sources byte for byte. Builds used cached Lean dependencies and
the c-3 manifests at 200 runs. Gas sums the manifest calls in revm.
Headroom is relative to EIP-170 (24,576 B).
`inside` counts static `A` records with that operation in the facts.

| Project | Gas | Bytes | Headroom | inside | Build seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| v15 | 3,349,139 | 10,749 | 13,827 | 1 | 490.47 |
| v32 | 2,276,747 | 17,680 | 6,896 | 0 | 127.74 |
| mix | 8,840 | 334 | 24,242 | 0 | 58.13 |
| Arr.window | 195 | 54 | 24,522 | 0 | 4.88 |
| Merkle.verify | 4,085 | 96 | 24,480 | 0 | 17.25 |
| Calldata.sum | 694 | 73 | 24,503 | 0 | 2.97 |
| Math.mulDivPlain | 156 | 147 | 24,429 | 0 | 1.90 |
| Exp64.pow | 6,487 | 4,701 | 19,875 | 0 | 14.22 |

The serial prototype took 663.60 s on v15, above the c-3 build's
612.49 s. The paired run took 490.47 s. Control gas fell from
92,524 to 55,660.
The NTT and INTT inner loops now cost 597,504 and 560,640 gas across
512 groups each, down from 616,448 and 585,728
across 2,048 individual iterations.

### Trial ledger

Each cell gives gas / bytes / inside / seconds for a passing layout.
The IDs are those printed by `ADDER_BUILD_TRACE=1` for bounded projects.
The development retry was unnecessary. A dash means no trial ran.
The planner found no eligible motion on v32 or mix, and no eligible
grouping or motion on the v15 Export graph.

| ID and trial | v15 Export | v15 Planned | v32 Export | mix Planned |
| --- | ---: | ---: | ---: | ---: |
| 0 Development | 5,260,204 / 11,739 / 29 / 9.85 | 5,044,765 / 12,290 / 29 / 4.05 | 2,849,183 / 20,283 / 38 / 8.37 | 15,710 / 215 / 0 / 11.67 |
| 2 Align + fuse | 4,502,527 / 10,577 / 3 / 41.64 | 4,235,999 / 10,850 / 3 / 29.35 | 2,311,807 / 18,775 / 0 / 7.80 | 13,454 / 189 / 0 / 2.12 |
| 3 Pinned cascade | 4,502,733 / 10,578 / 3 / 28.12 | 4,236,233 / 10,853 / 3 / 16.52 | 2,312,507 / 18,689 / 0 / 6.02 | 13,454 / 189 / 0 / 1.65 |
| 4 Combined | 4,192,099 / 9,583 / 3 / 27.28 | 3,919,597 / 10,001 / 3 / 20.46 | 2,285,419 / 17,967 / 0 / 8.36 | 12,750 / 197 / 0 / 1.25 |
| 5 Combined cascade | 4,192,105 / 9,584 / 3 / 28.24 | 3,919,603 / 10,002 / 3 / 20.94 | 2,285,313 / 17,878 / 0 / 8.80 | 12,750 / 197 / 0 / 1.24 |
| 6 P1 | 3,795,764 / 9,097 / 1 / 32.17 | 3,487,761 / 9,507 / 1 / 25.68 | 2,276,859 / 17,770 / 0 / 11.30 | 9,736 / 172 / 0 / 1.25 |
| 7 P1 cascade | 3,795,770 / 9,098 / 1 / 33.60 | 3,487,767 / 9,508 / 1 / 26.42 | **2,276,747 / 17,680 / 0 / 11.90** | 9,736 / 172 / 0 / 1.24 |
| 8 Full expansion | 3,784,100 / 11,291 / 1 / 38.90 | 3,482,867 / 12,042 / 1 / 31.88 | 2,293,235 / 17,819 / 0 / 19.28 | 9,034 / 357 / 0 / 1.78 |
| 9 Groups of two | — | 3,468,995 / 9,930 / 1 / 25.90 | 2,277,921 / 19,868 / 0 / 22.98 | 9,160 / 227 / 0 / 4.45 |
| 10 Invariant motion | — | 3,393,171 / 9,531 / 1 / 24.04 | — | — |
| 11 Groups of four | — | 3,398,339 / 10,740 / 1 / 29.35 | 2,284,417 / 19,088 / 0 / 19.54 | **8,840 / 334 / 0 / 12.71** |
| 12 Forwarding | 3,914,290 / 9,437 / 1 / 31.81 | 3,607,363 / 9,856 / 1 / 27.59 | 2,276,813 / 17,687 / 0 / 10.13 | 9,800 / 170 / 0 / 1.23 |
| 13 Word and ROM | 3,794,406 / 9,093 / 1 / 27.51 | 3,487,427 / 9,503 / 1 / 24.10 | 2,296,705 / 17,824 / 0 / 18.67 | 9,736 / 172 / 0 / 1.18 |
| 14 Motion then four | — | **3,349,139 / 10,749 / 1 / 29.39** | — | — |

In the full expansion of mix, the four call sites now keep 28
bounds records including four `BI` records. Lean accepted 36 literal
entry proofs, up from four when the unreachable parent counted. Gas fell
from 22,842 to 9,034 and guards from 19 to zero. The same trial before
frame expansion (mix Export) cost 11,018 gas / 369 B / zero guards
in 1.02 s. Grouping by four still wins.

Full expansion on v15 Planned retains 572 bounds records, including
29 `BI` records counted with repetitions. Its guard count fell from 188
to one. The generator emitted 415 literal entry proofs there
and 387 in the winning layout. The full trial also passed `adder verify`
in 362.86 s with 3,055.0 MiB peak RSS across 73 modules.

Both v15 groupings leave only the original guard in unit 21. Neither
NTT nor INTT adds a guard. The v32 two-way trial includes `dot` (body
16, witness unit 17). The regular four-way trial groups body 22 alone.
A separate experiment raised only the per-site cap to 768 so the
243-node `dot` could spend 740 nodes. It measured 2,290,433 gas /
19,024 B / zero guards in 20.05 s. It lost by 13,686 gas, so the planner
keeps the smaller cap.

On v15 Planned, a separate ordering experiment gave byte-identical
results in both orders for each width. Motion then two and two then
motion each took 27.78 s at 3,380,883 gas / 9,943 B / one guard.
Motion then four and four then motion took 32.96 and 32.95 s at the
winning price and size. Only the selected order and width enter the
automatic search. Forcing mode 32 in the release compiler reproduced
the two-way result in 31.54 s. Losing layouts are measurements, with no claim
that every rejected layout was verified.

### Proof and corpus replay

Both ML-DSA builds and the standalone rounds replacement passed
`adder verify` and `adder audit` with only `[propext, Quot.sound]`,
two negative checks and kernel replay. Timings include proof generation
or audit replay respectively. Peak RSS is the largest individual
process observed at 350 ms intervals, in MiB. No run needed a retry
at the higher memory limit. The v15 proof ran on an isolated
copy of the chosen trial. Both planner outputs matched their audited
runtimes and all seven associated proof input files.

| Runtime | Modules | Verify s / peak MiB | Audit s / peak MiB | SHA-256 of runtime bytes |
| --- | ---: | ---: | ---: | --- |
| v15 | 74 | 278.03 / 1,798.2 | 240.15 / 1,508.9 | `e0aa4c64ba28f746fcb61bc2a560c54af97837436154531e2dc8ff2bec8ea608` |
| v32 | 45 | 223.09 / 2,191.3 | 166.87 / 1,941.0 | `614bfa1ba40a4fb63866f7b4a675c6ca2394451bcb6aa3358d5492e5ff02d8bb` |
| rounds | 8 | 59.13 / 1,702.4 | 62.04 / 1,685.0 | `3328a61866e3b9805094df90ff8c274d55d4c700c5e2c33c4403a15f56835821` |

The f-3 `direct adder` driver accepted all 3,163 expected decisions on
each build. Gas comparisons pair case IDs with the c-3 release TSVs.

| Source | Corpus gas c-3 → c-4 | Cheaper | Tied | Costlier |
| --- | ---: | ---: | ---: | ---: |
| v15 | 4,666,772,023 → 4,617,632,311 | 2,232 | 931 | 0 |
| v32 | 3,118,081,560 → 3,118,081,560 | 0 | 3,163 | 0 |

### CompactShrink spot check

The search took about three minutes within the five-minute limit.
It used the same two exports and raw frames as the merged experiment
above. Proof time was measured separately.

No `rounds` loop was eligible for expansion. An alternative hot-body
layout saved 1,092 gas (1,593,035 → 1,591,943) and two bytes
(2,215 → 2,213), with zero guards. Layout took approximately 153 s.
This is a standalone layout gain.

The `binding` baseline stays at 412,246 gas / 5,209 B with simplification
disabled. Enabling simplification produced the following raw returns.
All three failed Lean rewrite replay on a shift over a loop result
(`0/115` or `0/93`), so none qualified for audit or replacement.

| binding trial | Gas | Bytes | inside | Seconds |
| --- | ---: | ---: | ---: | ---: |
| Full | 406,226 | 5,424 | 0 | 30.51 |
| Two | 406,310 | 5,311 | 0 | 30.86 |
| Four | 405,891 | 5,605 | 0 | 31.63 |

No composite Ziren transaction was rerun.

### Reproduction

Use the c-1 project setup above in separate scratch directories, with
the corresponding checkout as `adder_path`. The six-file SHA-256 values
in that section apply unchanged. Use the archived c-3 or f-3 inputs,
including `calls.bin`, `cases.tsv`, the adapter and the `direct` binary.
Benchmark projects, vectors and logs stay outside the repository.
Run the following from the checkout with the prepared projects in
separate directories under `$D`. The first build warms the exports.
The tables use the wall time printed by the release build, including
any export work. Other checks ran concurrently, so these are individual
observations on this Mac.

```bash
set -euo pipefail
D=/tmp/adder-dx/c4
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 TMPDIR="$D"
export PATH="$PWD/target/release:$PATH"
cargo build --release --workspace
for v in v15 v32 mix window verify sum muldiv pow; do
  (cd "$D/$v"
   cat src/*.lean | shasum -a 256
   adder build --fast
   ADDER_BUILD_TRACE=1 adder build
   adder profile)
done
for v in v15 v32; do
  p="$D/$v"
  (cd "$p" && /usr/bin/time -l adder verify &&
    /usr/bin/time -l adder audit .adder/out/mldsa.hex)
  xxd -r -p "$p/.adder/out/mldsa.hex" > "$D/vectors/deployed.bin"
  (cd "$D" && /tmp/adder-dx/f3/direct adder > "$v.tsv")
  paste "/tmp/adder-dx/c3/release-$v.tsv" "$D/$v.tsv" |
    awk 'NF!=4 || $1!=NR-1 || $3!=$1 {bad=1}
         {a+=$2; b+=$4; c+=($4<$2); t+=($4==$2); m+=($4>$2)}
         END {if (bad || NR!=3163) exit 1; print a,b,c,t,m}'
done
make test
make check
```

For isolated ML-DSA trials use the c-2 Bash ablation command with all
five P1 flags. Append `--expand "$mode" --budget "$budget"`, using
14,557 on v15 Planned and 6,384 on v32 Export. Modes 1, 2, 3, 4, 32 and
34 mean full, two, motion, four, motion then two and motion then four.

For mix Planned set `graph=Planned`, use
`opts=(--hot-body 0 --pin 1 --lanes 1 --lazy-mod 1 --cascade 1)`
and a budget of 23,892.
Regenerate the static entry counts after verification with
`grep -h "theorem entry.*litEntryOk" .adder/Artifact*.lean | wc -l`.
Count guards with `awk '$1=="A" && $4=="inside"{n++} END{print n+0}' "$out/code.facts"`.

To repeat the two exploratory variants, use an isolated source copy.
For reverse order, swap the two `pass` calls in the 32/34 branch of
`expand.rs` and emit `{group}THEN\n{motion}`. For wide dot alone change
`(*left).min(384)` to `(*left).min(768)`, rebuild and use mode 4 on v32.

For the standalone Ziren measurements run these from scratch copies of
the respective generated projects, with a fresh output directory for
each trial. Pass the original raw ABI words without a selector to
`evmrun call` and check the return against the manifest.

```bash
common=(--runs 200 --turns 8 --shapes 0 --beam 3 --moves 3 --swap 6 --again 0)
# rounds
adder __candidate .adder/Export.graph r "${common[@]}" --hot 0 \
  --hot-body 1 --hot-body 5 --hot-body 7 --expand 0
evmrun call r/code.hex "$rounds_calldata"
for e in hex gas ir low plan rewrite facts; do
  cp "r/code.$e" ".adder/out/rounds.$e"
done
: > .adder/out/rounds.frames
adder verify && adder audit .adder/out/rounds.hex
# binding
for mode in 1 2 4; do
  adder __candidate .adder/Export.graph "b$mode" "${common[@]}" --hot 1 --pin 1 \
    --hot-body 15 --hot-body 1 --hot-body 5 --expand "$mode"
  evmrun call "b$mode/code.hex" "$binding_calldata"
  for e in hex gas ir low plan rewrite facts; do
    cp "b$mode/code.$e" ".adder/out/binding.$e"
  done
  : > .adder/out/binding.frames
  if adder verify; then adder audit .adder/out/binding.hex; fi
done
```
