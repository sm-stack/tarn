# Stage c-11 · Keeping checked arithmetic inside its ABI route

On the [guarded contract](../../examples/highlevel/c11/guarded/src/Main.lean), `isqrt(0)` dropped from **1,433 to 158 gas**. Its trace went from 48 conditional jumps, three multiplies and a division to three conditional jumps and no arithmetic from the quote. A successful quote uses **550 gas**, below the 613 gas Solidity control even with all three zero guards in place.

## Osaka measurements

I built the release compiler at `831665f5d504dfc0f2d8a43db19e1d779bebc91d` before editing and used the same sources, manifests and 200-run project settings for both compilers. The typed baseline uses the additive Prelude definition of `U256.clz` to export the same graphs for the old optimizer. The original benchmark rows use the original Lean sources. The earlier side report measured 1,451 and 500 bytes on an older revision. The measurements below use the requested revision.

Bytes are deployed runtime. Gas is revm execution including dispatch and memory, excluding transaction intrinsic gas. Root columns give the minimum, median and maximum over 11 named roots. The quote column gives the cost of each of five successful swaps. The sum includes those 16 calls and nine reverts.

| Source and compiler | Bytes | Root min | Median | Max | Quote | 25-call sum |
|---|---:|---:|---:|---:|---:|---:|
| Typed A guarded, 831665f | 1,362 | 1,433 | 1,627 | 2,002 | 1,808 | 33,219 |
| Typed A guarded, c-11 | 599 | 158 | 357 | 742 | 550 | 9,172 |
| [Typed B control](../../examples/highlevel/c11/control/src/Main.lean), 831665f | 447 | 152 | 341 | 716 | 544 | 8,586 |
| Typed B control, c-11 | 334 | 153 | 346 | 731 | 404 | 7,806 |
| Original A, 831665f | 1,353 | 1,432 | 1,608 | 1,983 | 1,777 | 32,725 |
| Original A, c-11 | 617 | 172 | 353 | 738 | 568 | 9,308 |
| Original B, 831665f | 447 | 162 | 336 | 711 | 544 | 8,558 |
| Original B, c-11 | 338 | 170 | 353 | 738 | 404 | 7,923 |
| solc A guarded | 416 | 226 | 465 | 1,050 | 758 | 12,112 |
| solc B control | 369 | 226 | 465 | 1,050 | 613 | 10,979 |

The two typed sources differ by the early return in `checkedMul`. Both use `y.clz` for the initial estimate. The reader accepts a mutable natural as loop state, so the helper uses word operations on naturals and wraps the result when returning to `U256`. Both panels execute two calldata loads and three conditional jumps at zero. Layout and stack cleanup still cost A an extra 5 gas at zero and 11 on larger roots. Guarded swaps retain their own extra branches. B trades a small increase in root gas for smaller code and cheaper quotes.

I rebuilt the Solidity references with 0.8.35, `--evm-version osaka --via-ir --optimize --optimize-runs 200 --no-cbor-metadata`. Creation and runtime matched both saved references byte for byte. The side benchmark's `meter` and `vectors.json` checked each row against 2,418 calls, including nine ABI probes, 1,000 seeded roots, 1,000 seeded quotes and 384 square neighbors in addition to the 25 manifest cases. All matched status and output with zero storage writes.

## Why the guard escaped

The exported graph distributes the continuation of a checked multiply over its return paths. In A, 20 ordered requirements and the result are choices on the same outer test. Grouping used to start a new branch when an additional requirement depended on a value later than the current leader. Several requirement-only branches then kept their results live until the final choice. The failing grouped schedule needed a stack word beyond DUP16. The old plan had 21 forks on the dispatch test. Separate diamonds repeatedly tested dispatch and computed shared swap expressions before the route was settled. The new plan has one fork on that test.

A group used only for requirements can move forward until a value consumer anchors it. The layout now advances its leader, keeps the requirement queue in source order and lets `Asking::lay` enforce failure and loop barriers. For a common test across results and multiple static requirements the compiler tries the grouped layout first. It also emits early input loads in their dominating region in grouped source order. This removes the repeated selector decisions without matching ABI names or constants. The existing fallback remains for layouts that cannot group, including incompatible ordering constraints. This does not bound the size of the exported continuation tree itself.

A later array allocation can depend on a length check for the preceding array. Moving that check past the next array base broke proof generation for the c10 dynamic return fixture even though its four Foundry tests passed. The compiler now rejects a grouped layout that would move the requirement across that boundary. A unit test exercises the boundary directly.

The regression in `src/regression.rs` builds both fixtures from source with IR checks, caps runtime size and gas, and checks the trace at zero and at four. It also checks a successful quote. The 25-case manifests cover failure priority and overflow boundaries. A second test builds 24 distinct guarded products and checks a single dispatch jump on the sibling path, then checks the first and third failures and a success on the guarded path.

## Block optimizations

- **Boolean normalization.** Equality to one and double zero tests disappear only on known flags from EQ, LT or ISZERO. The refinement proof in `Adder/Simplify.lean` checks the flag range. Small guarded graphs with equality to one can enter simplification even above the usual choice limit. Loop projections keep their explicit word wrap because the refinement cannot establish a word bound there.
- **Local reuse.** The hot scalar alternative interns up to 16 word loads, literals, products and flags, clearing at choices and loop projections. This gives the scheduler a DUP source without extending every value across branches. Full sharing remains available. In the selected typed B runtime, static CALLDATALOAD and MUL counts fell from 26 and 14 to four and three.
- **Stack scheduling.** Move dead pops ahead of a fresh literal and delay a DUP across address pushes and MLOADs while the new source fits DUP16. For hot or bounded joins, try rotations in both directions of up to eight literal/copy instructions before 4–24 swaps. Rebuild the exact slot permutation with cycle ordering and keep only shorter output. Tags and call relocations stay pinned. The revm test uses the shuffle from the Broadcaster example and compares every slot and the gas delta. Whole-program savings also depend on which candidate wins project search.
- **Counter.** [Check.lean](../../formal/Adder/Check.lean#L732) creates a predecessor tag only for ADD of a positive counter and the literal `W - 1`, in either order. The same rule set rejects SUB and evaluates NOT of a literal. [Loop.lean](../../formal/Adder/Loop.lean#L216) requires the predecessor tag. For project loops with an early exit the literal cap can greatly overstate expected trips. Pricing the constant with the estimated turns allows `PUSH0 NOT ADD` in both panels, saving 31 bytes at two extra gas per executed decrement. Long-running loops can still choose the wide literal.

## Other projects

I called both builds with the same calldata via `evmrun call` and checked results and reverts. Broadcaster uses the two storage proofs in [mainnet.json](../../benchmarks/broadcaster/mainnet.json) with the header and RLP-encoded proof lists. The other rows use the project manifests.

| Project | Bytes before → after | Execution before → after |
|---|---:|---:|
| f7, five successes | 1,834 → 2,095 | 20,730 → 17,025 |
| f7, all ten cases | same builds | 32,906 → 30,916 |
| Broadcaster, proof 1 | 4,024 → 3,788 | 217,561 → 212,122 |
| Broadcaster, proof 2 | same builds | 217,580 → 211,767 |
| p2/bls, each of two calls | 179 → 179 | 103,540 → 103,540 |

The f7 search chose a four-way expanded loop for the successful-call workload. The 261 extra bytes and four slower reverts are real costs. In manifest order the five reverts changed by +1,278, +243, −292, +243 and +243 gas. The successful cases all improved.

## High-level gas checks

The Merkle project fell from 343 to 339 bytes and from 3,412 to 3,373 weighted gas. I rebuilt the baseline and checked all path lengths 0 through 32 against the checked low-level fixture. The old exact difference was `99 + 3*(n % 4)`. The new exact difference is `93 + 3*(n % 4) - 3*(n // 4)`, saving 6–30 gas. The benchmark now requires those lower numbers at every length. Its byte comparisons and the other gas expectations are unchanged.

The first benchmark run stopped at the old exact Merkle expectation. `make -C examples/highlevel bench` passed with the tighter check. I also compared optimized runtimes directly across revisions for all 71 project inputs. Outputs agreed throughout. Sum (33 calls) and BabyScalar (three calls) were flat. Merkle (33 calls) saved 558 gas in total and combine (two calls) saved three gas each. No call in that comparison regressed.

## Reproduction

Run from the repository root with the pinned toolchain. The project test command uses a development build. The measurements above use the optimized output of the subsequent build.

```bash
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2
(cd formal && lake build)
cargo build --release --bin adder
cargo build --release -p evmrun
cargo test --release --lib
cargo test --release --bin adder --test differential
cargo test --release --test regression checked_multiply_does_not_leak_into_sibling_selector
cargo test --release --test project osaka_clz -- --ignored --exact
adder="$PWD/target/release/adder"
for p in examples/highlevel/c11/{guarded,control} examples/highlevel/f7 benchmarks/broadcaster examples/highlevel/p2/bls
do
  (
    set -e
    cd "$p"
    if grep -q '^\[\[test\]\]' Adder.toml; then "$adder" test; fi
    "$adder" build -j 2
    if [ "$p" != examples/highlevel/p2/bls ]; then
      "$adder" verify -j 2
      "$adder" audit -j 2
    fi
  ) || exit 1
done
(cd examples/highlevel && lake build)
for p in . merklePath f5/sum f5/merkle combinators baby
do
  (cd "examples/highlevel/$p" && "$adder" build -j 2) || exit 1
done
make -C examples/highlevel bench
```

## Verification record

The formal Lake build passed (91 jobs). The release suites passed 227 library tests, 54 binary tests, the 100-seed differential run, the selector regression, the gas ratchet with Foundry, PGO selection and the Osaka CLZ integration. The two math projects passed 25 revm tests each, f7 passed ten and BLS passed two.

All four requested projects passed both `adder verify -j 2` and `adder audit -j 2`. Each reported `[propext, Quot.sound]`, both tamper checks and a successful `leanchecker --fresh AuditReplay` during audit. I matched the deployed bytes to both logs by SHA-256. Clean rebuilds of both panels, f7, Broadcaster and BLS reproduced all output files.

The additional c10 regression run passed the first 12 fixtures before failing on `tails`. After fixing the allocation boundary I reran `tails` separately. Its IR check, four revm cases, four Foundry tests, verification and fresh audit passed at 10,960 bytes. I compared clean builds of `multi` and `consumer`, the other two fixtures with multiple array allocations. Their outputs were identical before and after the fix. I did not repeat the full 13-fixture run.

| Runtime | SHA-256 |
|---|---|
| A | `28c3dea57dd2530e5a6370bd1d7a2f65842d3d732bada030b53a8fc3a8596da0` |
| B | `dc237e6c38343caeac4ee690b0f513bd65fdee46c5183b751ab9e2d8f359fca3` |
| f7 | `c15e4c44f7fa0c282a2246ae4a2f2bc10e2b7da65b3c978bf207ad5abc6ca8d3` |
| Broadcaster | `1bef6acab6d82bac5710fae342c2edeae628395ddcf5f455a845352c78b5b759` |

The diff against `55f6ba9` is empty for `Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean`. The two Lean changes are the surface definition and proved refinement rules.
