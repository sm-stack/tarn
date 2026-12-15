# Stage s-4 · Faster release builds with identical bytecode

All five projects produced exactly the saved runtime and creation files from `3e498036520dbb87013eb3cee78d0ecc1ddba5c2`. The changes are confined to Rust, dependency declarations and this report. The largest measured opportunity for c-12 is the 1,269 gas difference in WOTS+ dispatch. No opcode rewrite from that analysis ships in s-4.

## Build wall time

Seconds from `/usr/bin/time -p`, one observation per cell. The ratio divides the [recorded f-8 build](readability-gaps-f8.md) by the first s-4 build. A dash means there is no matched historical timing.

| Project | f-8 | First s-4 | Historical ratio | Final s-4, warm Lake export |
| --- | ---: | ---: | ---: | ---: |
| Broadcaster | 321.81 | 111.81 | 2.88× | 107.91 |
| Falcon-512 | 270.24 | 68.97 | 3.92× | 60.42 |
| leanSPHINCS | 1,485.91 | 240.38 | 6.18× | 121.93 |
| f7 | — | 18.40 | — | 17.30 |
| c11/guarded | — | 12.50 | — | 9.66 |

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
make build
# In each project, with the release binary on PATH
ADDER_BUILD_TRACE=1 /usr/bin/time -p adder build --no-cache -j 2
```

I used isolated project copies with the pinned sources and a prepared Adder library on a shared 12-core Apple Silicon Mac with 24 GB of RAM. Both s-4 columns bypass Adder caches. The first builds had fresh project exports. Lake could reuse those exports for the final binary. The f-8 runs used existing Lake caches and overlapping workloads. Other jobs ran during s-4 too, including overlap between the warm Broadcaster and SPHINCS runs. These are historical comparisons, with no controlled estimate of each change's contribution.

The first SPHINCS build included the search, scheduling and layout reuse changes. It preceded the bounds change, partition scheduling refinement and shared execution prices. The other first runs included those refinements. The final column includes the last price helper refactor and retains `keep_spills` in every key. I checked both sets of outputs.

## Work saved

`-j` takes precedence over `CHECK_JOBS` and retains the existing one-to-four Lean job limit. Mixed partition trials also limit simultaneous Lean sections to two. `--opt-jobs N` sets a separate positive Rust worker count on build, verify and audit. It defaults to `min(available_parallelism, 8)`, eight here. Memory varies with search width. I saw a wide f7 `--hot 0` worker reach about 3.35 GiB RSS and a guarded worker about 0.75 GiB. Use a lower explicit worker count on memory-constrained hosts.

Development retries remain conditional. Independent release trials can run together while waiting for a deployable baseline. Counted-loop combinations wait for the profile, edits use the frozen winning seed, and the combined edit waits for its component prices. The parent replays successes and failures in original trial order, retaining each trial's flags and the existing tie rules. Worker completion order never ranks candidates.

| Final release build | Logical trials | Distinct layouts | Codegens skipped | Distinct revm workload prices |
| --- | ---: | ---: | ---: | ---: |
| f7 | 15 | 14 | 1 | 7 |
| Broadcaster | 7 | 7 | 0 | 0 |
| Falcon-512 | 13 | 13 | 0 | 10 |
| leanSPHINCS | 12 | 9 | 3 | 1 |
| c11/guarded | 13 | 10 | 3 | 3 |

Each immutable export has a table keyed by the complete rewrite certificates, copy settings and effective codegen options. The certificates encode rewritten graphs and node maps, including body graphs. The key includes applicable scalar and detached alternatives, and conservatively retains expansion parameters for edited graphs. Region-only and counted-loop options drop out when inapplicable. A hash hit still requires equality. The first trial supplies the layout files or refusal to its aliases. Trial 6 reuses 3 on f7. SPHINCS additionally shares 5 with 3 and 9 with 7. Guarded shares 5 and 6 with 3 and 18 with 10. Trace times for aliases repeat the representative's time.

Both bounded projects had distinct effective inputs throughout. Equal final code can still arise after layout. For a fixed workload the parent reuses a price only for matching runtime and optional ROM bytes. The three deployable SPHINCS trials all matched. Broadcaster uses a static build objective, so its separate gas checks below do not count toward this table.

## Rust CPU samples

I sampled release `__candidate` processes from the starting revision with macOS `sample PID 8 1` on the saved exports. Each percentage counts the outermost matching frame per sample. Columns are inclusive and overlap. These short windows describe where to optimize, and cannot establish whole-build percentages.

| Project | Samples | Structured variants | Layout | Stack | `arrangements_new` | `bounds::search` | Regions |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Broadcaster | 5,292 | 99.5% | 99.5% | 98.1% | 88.7% | 0.2% | 1.0% |
| Falcon-512 | 6,134 | 37.8% | 37.8% | 26.5% | 34.8% | 60.4% | <0.1% |
| leanSPHINCS | 6,412 | 98.1% | 98.1% | 82.9% | 77.0% | 0% | 9.8% |

The first two used `--runs 200 --turns 8 --hot 1 --align-turns 1 --fuse-count 1 --bounded-joins 1 --places 32 --deep-operands 1 --shapes 0 --beam 3 --moves 3 --swap 6 --again 0`. SPHINCS used `--runs 10000 --turns 8 --hot 1 --cascade 1 --beam 6 --moves 4 --swap 6 --again 0`. The named moves and simplify frames each accounted for at most two samples. Inlining limits what a symbol count can show.

- **Stack search.** In table order, `DefaultHasher::write` had 954, 1,140 and 824 self samples. Tiny allocations and frees together had 1,195, 906 and 1,647. The search now mutates a scratch stack, stores accepted stacks in a reusable word buffer and indexes them by full slice equality with a fast hash. Contiguous node ranges preserve breadth-first order. Pre-encoded loads and parent links defer byte assembly until a goal is returned. A strictly cheaper path supersedes a pending node while existing descendants retain their original path. Cleanup keeps the first visit. Pin sorting reads byte lengths without copying previous chunks.
- **Bounds.** Falcon spent 3,703 samples in recursive bounds search. Sorted nonzero coefficients now update in place. Backtracking restores the applied prefix even on arithmetic overflow. The visited set copies a slice only when new. Reducer order, search budgets and proof selection stay unchanged.

After the changes the sampled Broadcaster and Falcon commands took 1.39 and 3.52 seconds, respectively. Their entire candidate output directories matched the originals.

## Byte identity and checks

The f7 output is `proof` and the guarded output is `benchmath`. Both the raw hex files and SHA-256 of the decoded bytes matched before and after. Each row gives the common value. Four exports matched byte for byte. Guarded reordered independent literals and a CLZ node, so I also ran the starting compiler's winning `--runs 200 --turns 8 --hot 0` trial on the fresh graph and compared its bytes with the reference.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `proof.hex` | 2095 | `c15e4c44f7fa0c282a2246ae4a2f2bc10e2b7da65b3c978bf207ad5abc6ca8d3` |
| `proof.creation.hex` | 2105 | `7d47587896799e399a167a48c890d34ec450bbb0f3433a4472487de499d85acc` |
| `benchmath.hex` | 599 | `28c3dea57dd2530e5a6370bd1d7a2f65842d3d732bada030b53a8fc3a8596da0` |
| `benchmath.creation.hex` | 609 | `c92425561a16765625735531b7fb2057bbaf30874de11e25381bed845f76ddab` |
| `broadcaster.hex` | 3788 | `1bef6acab6d82bac5710fae342c2edeae628395ddcf5f455a845352c78b5b759` |
| `broadcaster.creation.hex` | 3798 | `400934a73f52e6d76bbd496d2e5dbb7e5b83c29dbf84be45adf17f71171d2b96` |
| `falcon512.hex` | 4678 | `da6a9c93c1577ea755543a41702a32bbfecc9b34b9b87350370417a6fecadea2` |
| `falcon512.creation.hex` | 4688 | `228e8976482fcf1fcbb17878a556653c04f02b70ba45d710e0303b8f57b6e45c` |
| `sphincs.hex` | 23353 | `eb2a9b070c8648f048866a986c273a6f73949f3bcfabc053e261cc4eda531924` |
| `sphincs.creation.hex` | 23363 | `b559ce5de19181ac0c775e49172336254e96df6ebe3b88ea7b493467eea1662e` |

Execution gas was 17,025 across five f7 cases, 6,497 across 16 guarded cases and 831,083 on Falcon KAT16. For Broadcaster I encoded the two calls from the mainnet fixture in a scratch project and measured 212,122 and 211,767 with `adder profile` for slots 2 and 5. The two SPHINCS calls below sum to 144,913.

`make build`, `cargo test --release --lib` (230 tests), `cargo test --release --bin adder` (61 tests) and the two `optimizer_jobs` integration tests passed. The Lake regression builds guarded with `-j 1 --no-cache` and compares runtime and creation SHA-256 between `--opt-jobs 1` and `--opt-jobs 4`. Unit coverage includes distinct rewrites, option normalization, Lean slot limits, first-tie retention and rollback. No SPHINCS verification or audit was run. The Lean tree and `build.rs` are unchanged from the start. Lang, Plain and Evm have zero diff against `55f6ba9`, and Check has zero diff against `df6ec75`.

## leanSPHINCS X-ray for Wave 4, c-12

The input is the 112-line f-8 verifier (`git show d97fdf0:docs/design/lean-sphincs/src/Main.lean`). See the [current port](../../benchmarks/lean-sphincs/src/Main.lean). The external optimizer was an offline diagnostic only. None of its replacements enter the compiler or the proof path.

A revm Osaka inspector recorded the PC and the change in gas remaining across every instruction. I used the two selector-prefixed calls in [Adder.toml](../../benchmarks/lean-sphincs/Adder.toml) on all three saved runtimes, checked that each returned one and reconciled each sum with transaction gas less intrinsic and calldata charges. Gas includes dispatch and memory growth. These two successful calls say nothing about the invalid-signature distribution.

| Runtime | Bytes | key0_0 | kat | WOTS+ only, key0_0 / kat | Other code, key0_0 / kat |
| --- | ---: | ---: | ---: | ---: | ---: |
| f-8 and s-4 | 23,353 | 72,463 | 72,450 | 46,490 / 46,492 | 25,973 / 25,958 |
| Wave 2b | 23,667 | 71,194 | 71,181 | 45,221 / 45,223 | 25,973 / 25,958 |
| ZeroDev | 23,198 | 70,681 | 70,668 | 45,064 / 45,066 | 25,617 / 25,602 |

WOTS+ covers half-open PC ranges `[2b36,5414)`, `[2b36,554e)` and `[3440,5a9e)` respectively, in hex. Call sites and return continuations belong to other code. Control SHA-256 values are `0283227c32aa22cd62b1cd5b15270be0d66a76cebc960c97e508f942ccc59fd1` for Wave 2b and `f84d955f3b04aa214b50d768cffaeb792b2dabf7fd6d73c332094f71bf3b4f52` for ZeroDev.

### What ran

For execution totals a block starts at entry, at a JUMPDEST or after a terminator, and includes its terminating instruction. The two f-8 traces execute 13,281 and 13,276 instructions in 668 and 660 distinct blocks respectively. The following leading blocks have identical totals on both calls.

| Start PC | Visits | Gas summed over visits | Disassembly excerpt and purpose |
| --- | ---: | ---: | --- |
| 2b36 | 3 | 801 | `PUSH1 3a MSTORE PUSH1 3e PUSH0 KECCAK256`, packed checksum and first digit dispatch |
| 5407 | 3 | 558 | `PUSH2 031e MSTORE PUSH2 02b0 PUSH1 80 KECCAK256 SWAP1 JUMP`, return the leaf |
| 544b | 2 | 248 | `PUSH1 28 MSTORE SWAP4 PUSH1 3a MSTORE`, path hash and next branch |
| 51c4 | 3 | 243 | `SWAP2 PUSH1 74 SHR PUSH1 0f AND PUSH1 0f SUB`, endpoint 34 |
| 548b, 54ca, 5509 | 2 each | 242 each | `PUSH1 4c PUSH0 KECCAK256` and the next sibling selection |

Grouping repeated code is more revealing. All three runtimes execute 812 KECCAK256 instructions costing 35,664 gas per call. The 540 static WOTS+ hash steps (36 × 15) run 600 times in total. The steps alone consume **37,798 / 37,800 gas** including stores and pushes. For example, at f-8 PC `2c7c` the entire step is `JUMPDEST PUSH1 08 PUSH1 27 MSTORE8 PUSH1 28 MSTORE PUSH1 3a PUSH0 KECCAK256`. It costs 63 gas. A zero step uses PUSH0 and costs one less. These steps cost exactly the same in each control.

### Local oracle

I reused the local [msooseth/evmopt](https://github.com/msooseth/evmopt/tree/7154fe5598254c8c2ed95c2ee4d34d390aff9add) build at `7154fe5598254c8c2ed95c2ee4d34d390aff9add`. Disassemble the decoded runtime, split at jump destinations, control transfers and unsupported operations, retain each nonempty interior including single instructions, and render PUSH2 constants targeting a JUMPDEST as symbolic tags. Run `evmopt --fork osaka optimize block.txt` once per distinct text with a **two-second process timeout**. Check the echoed input and original byte count against the disassembly, then map the result back to every occurrence.

There were **973 interiors, 265 distinct inputs, zero timeouts and seven improved sites**. The interiors cover 22,321 bytes. The optimizer's summed local cost falls from 21,597 to 21,572 and size from 22,321 to 22,311. This gives **25 static gas and 10 bytes** before relocation. Multiplying each site's saving by actual visits gives **27 gas per valid call**. Byte savings count sites once. The oracle cannot compare different memory layouts or combine instructions across jumps.

| Pattern in stack order | Interior PCs | Gas saved per site | Bytes saved per site | Hits per call | Gas per call |
| --- | --- | ---: | ---: | --- | ---: |
| `PUSH0 DUP5 ADD CALLDATALOAD` → `DUP4 CALLDATALOAD` | 5415, 555e | 5 | 2 | 2, 1 | 15 |
| `PUSH0 EQ` → `ISZERO` after CALLVALUE and twice after SHL | 0000, 0077 | 2, 4 | 1, 2 | 1, 1 | 6 |
| Remove `PUSH0 OR` after `PUSH2 03ff AND` | 00ba | 5 | 2 | 1 | 5 |
| `CALLDATASIZE PUSH1 a4 DUP2 LT` → `CALLDATASIZE PUSH1 a4 CALLDATASIZE LT` | 0027 | 1 | 0 | 1 | 1 |
| `PUSH0 SWAP3 POP POP POP` → `POP POP POP PUSH0` | 0090 | 3 | 1 | 0 | 0 |

### Priorities for c-12

1. **Recover the 1,269 gas in WOTS+ dispatch first.** For a 256-bit word and `0 ≤ s ≤ 252`, the four selected bits of the complement are exactly `15 - ((d >>> s) & 15)`. Guard this range, since a logical shift beyond the word zero-fills. The 36 source shifts run from 252 to 112 in steps of four. At the final endpoint f-8 reuses an already shifted word at `52e7`. Keep the original digest for the checksum and share one complement per layer. Reuse it for the remaining step count and choose an encoding with 16-byte step spacing. At f-8 PC `2cd7`, the lookup uses `DUP4 PUSH1 f8 SHR PUSH1 0f AND PUSH1 0f SUB`, a packed offset table, BYTE and ADD. Wave 2b PC `2ce2` uses `DUP4 PUSH1 f4 SHR PUSH1 f0 AND`, then `PUSH2 2e08 SUB JUMP` after the address store. The masked high nibble already scales the count by 16.

   Across three layers, Wave 2b removes 210 nonzero pushes, 105 BYTE, 105 ADD, three SUB and six SWAP, while adding three NOT and three SHR. All cost three gas each, giving `3 × (210 + 105 + 105 + 3 + 6 − 3 − 3) = 1,269`. This is the measured effect of the combined algebra, dispatch and stack changes. Holding all other instructions fixed, replacing 108 `PUSH1 0f SUB` pairs with three shared NOTs would save `108 × 6 − 3 × 3 = 639` gas. The other 630 come from the net dispatch and stack changes, including removal of 105 table pushes and 105 BYTE instructions. Wave 2b uses a table for the last digit and grows by 314 bytes overall, still 909 bytes below EIP-170.
2. **Target the remaining 356 gas outside WOTS+.** On both calls Wave 2b spends 132 extra gas on 44 more SWAPs and 97 on ten more JUMPs and 17 more JUMPDESTs. Inspect the continuations at `5ba6–5c52` and the two shared path functions. Try changing the order of live arguments and returning values directly into the next path. ZeroDev places the paths inline. The remaining net 127 includes address construction, validation and memory differences. Preserve all existing error paths.
3. **Target the remaining 157 gas inside WOTS+.** Wave 2b uses 33 more SWAPs (99 gas), and MSTORE plus MSTORE8 costs 52 more including expansion. The other opcode differences net six. Compare Wave's wide address write in `2ce2` with ZeroDev's `PUSH1 23 PUSH1 23 MSTORE8` at `5984`. Try keeping the invariant prefix resident and writing only the changing byte. Check aliasing, memory growth, and stack order at the checksum and leaf return.
4. **Use the five local patterns as regression cases.** The 27 dynamic gas fall entirely outside WOTS+ and overlap the 356-gas target. The measured residual after matching Wave 2b is **513 gas** on either call. The local delta would leave 486 only if it survived relayout unchanged. Reprice complete linked code on both calls and check the invalid and reverting inputs before crediting any saving.
