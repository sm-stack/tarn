# The math of Uniswap v3 beside the original

The libraries that a pool of [Uniswap v3](https://github.com/Uniswap/v3-core)
(Uniswap Labs) computes with, in Lean, and two builds of the original pool to
measure against. This is the first stage: the pool itself, its ticks,
positions and oracle are not here yet. The licence is GPL-2.0-or-later and not
that of this repository, and the two files of FullMath are under MIT: see
[LICENSE](LICENSE).

| File | From | What it has |
| --- | --- | --- |
| [FullMath.lean](formal/FullMath.lean) | FullMath.sol | `a * b / d` through 512 bits. It needs nothing else of this directory |
| [FullMathProof.lean](formal/FullMathProof.lean) | | That it is exact |
| [Spec.lean](formal/Spec.lean) | | That the bytecode is, for a call of `mulDiv` |
| [BitMath.lean](formal/V3/BitMath.lean) | BitMath.sol | The highest and the lowest bit, with CLZ |
| [TickMath.lean](formal/V3/TickMath.lean) | TickMath.sol | The price at a tick and back |
| [SqrtPriceMath.lean](formal/V3/SqrtPriceMath.lean) | SqrtPriceMath.sol | Amounts between two prices and the price after an amount |
| [SwapMath.lean](formal/V3/SwapMath.lean) | SwapMath.sol | One step of a swap |
| [UnsafeMath.lean](formal/V3/UnsafeMath.lean), [LiquidityMath.lean](formal/V3/LiquidityMath.lean) | the same | A quotient rounded up, and liquidity with its change |
| [Main.lean](formal/Main.lean) | | Each of the 15 functions as a method, to compare it by itself |

## Two builds of the original

- **B0** is the pool as deployed: the creation code in the npm package
  `@uniswap/v3-core` 1.0.1, from solc 0.7.6 with 800 runs. Its hash is the
  `POOL_INIT_CODE_HASH` that the factory on mainnet puts into the address of
  every pool, and `make fetch` fails where it is another.
- **B1** is the `0.8` branch of the original at
  `6562c52e8f75f0c10f9deaf44861847585fc8129`, from solc 0.8.34 via IR for Osaka
  without metadata. That is a copy with another pragma.

| Bytes of the pool | B0 | B1, 200 runs | B1, 625 runs | B1, 800 runs |
| --- | ---: | ---: | ---: | ---: |
| creation | 22,728 | **21,757** | 22,121 | 22,347 |
| runtime | 22,142 | **21,097** | 21,461 | 21,687 |

`make baseline` sends both the same calls and asks for the same answers. Gas of
one call in a transaction of its own, under Osaka. The gas of the tokens and of
the callbacks is in it and the 21,000 of the transaction are not:

| Osaka | B0 | B1, 200 runs | B1, 625 runs | B1, 800 runs |
| --- | ---: | ---: | ---: | ---: |
| creation, the frame alone | 4,473,561 | **4,264,482** | 4,337,401 | 4,382,676 |
| initialize | **51,968** | 52,095 | 52,020 | 52,008 |
| mint, around the price | 299,483 | 298,106 | 297,682 | **297,625** |
| mint, again | 111,232 | 109,687 | 109,187 | **109,181** |
| mint, below the price | 143,992 | 143,085 | 142,764 | **142,725** |
| swap, within a tick | 112,608 | 110,196 | 109,848 | **109,830** |
| swap, exact output | 109,580 | 108,038 | 107,642 | **107,624** |
| swap, over a tick | 142,140 | 139,952 | 139,549 | **139,501** |
| swap, to a limit | 161,068 | 159,386 | 158,920 | **158,842** |
| flash | 83,006 | 81,661 | **81,425** | **81,425** |
| burn, a part | 119,562 | 119,032 | **118,872** | **118,872** |
| burn, all | 135,236 | 134,604 | 134,353 | **134,347** |
| burn, too much, reverts | **21,657** | 21,878 | 21,852 | 21,852 |
| collect | 48,106 | 47,427 | **47,338** | **47,338** |
| slot0 | 5,811 | **5,754** | 5,761 | 5,761 |
| liquidity | 5,507 | **5,439** | 5,445 | 5,445 |

## Results

Gas of one call to the contract with the 15 methods, less that of the same call
to a code that is only STOP. B1 is a contract with the same methods over the
original's libraries. Both answer the same. **Bold** is the lowest of a row.

The first figures have in them what each entry spends to find the method, which
is the order of a table and says nothing of the function. The last three
columns are without it: the same calls, less the gas up to and with the jump to
the method, as [the entries](#the-entries) have it. What a method spends on its
own arguments, on refusing value and on its return is still there. The lower B1
is the one with less gas in that column.

| Osaka | Tarn | B1, 200 runs | B1, 800 runs | Tarn against the lower | Tarn, method alone | Lower B1, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mulDiv, of 256 bits | **203** | 572 | 572 | -64.5% | **170** | 276 | -38.4% |
| mulDiv, of 512 bits | **552** | 818 | 818 | -32.5% | **519** | 522 | -0.6% |
| mulDivRoundingUp, of 512 bits | **613** | 745 | 745 | -17.7% | **558** | 647 | -13.8% |
| mulDiv, too large, reverts | **184** | 536 | 536 | -65.7% | **151** | 240 | -37.1% |
| divRoundingUp | **158** | 277 | 277 | -43.0% | **81** | 113 | -28.3% |
| mostSignificantBit † | **195** | 780 | 780 | -75.0% | **96** | 418 | -77.0% |
| leastSignificantBit † | **228** | 825 | 825 | -72.4% | **107** | 485 | -77.9% |
| getSqrtRatioAtTick, 0 | **1,045** | 1,070 | 1,049 | -0.4% | 902 | **797** | +13.2% |
| getSqrtRatioAtTick, 60 | **1,109** | 1,252 | 1,231 | -9.9% | **966** | 979 | -1.3% |
| getSqrtRatioAtTick, -200040 | **1,173** | 1,335 | 1,314 | -10.7% | **1,030** | 1,062 | -3.0% |
| getSqrtRatioAtTick, 524287 | **1,329** | 1,685 | 1,664 | -20.1% | **1,186** | 1,412 | -16.0% |
| getTickAtSqrtRatio, between two ticks † | **2,088** | 2,430 | 2,400 | -13.0% | **1,923** | 2,170 | -11.4% |
| getTickAtSqrtRatio, at a tick † | **2,084** | 2,412 | 2,382 | -12.5% | **1,919** | 2,152 | -10.8% |
| getNextSqrtPriceFromInput, token0 | **705** | 1,199 | 1,178 | -40.2% | **518** | 904 | -42.7% |
| getNextSqrtPriceFromInput, token1 | **480** | 913 | 904 | -46.9% | **293** | 630 | -53.5% |
| getNextSqrtPriceFromOutput, token0 | **729** | 1,353 | 1,338 | -45.5% | **520** | 957 | -45.7% |
| getNextSqrtPriceFromOutput, token1 | **533** | 950 | 938 | -43.2% | **324** | 557 | -41.8% |
| getAmount0Delta, rounded up | **733** | 946 | 940 | -22.0% | **502** | 798 | -37.1% |
| getAmount1Delta, rounded up | **583** | 895 | 895 | -34.9% | **330** | 687 | -52.0% |
| getAmount0Delta, signed | **849** | 1,107 | 1,107 | -23.3% | **574** | 789 | -27.2% |
| getAmount1Delta, signed | **675** | 730 | 709 | -4.8% | **378** | 633 | -40.3% |
| addDelta, more | 503 | **465** | **465** | +8.2% | **184** | 279 | -34.1% |
| addDelta, less | 572 | **486** | **486** | +17.7% | **253** | 300 | -15.7% |
| computeSwapStep, input to the target, token1 | **1,811** | 2,247 | 2,220 | -18.4% | **1,458** | 2,100 | -30.6% |
| computeSwapStep, input to the target, token0 | **1,834** | 2,178 | 2,163 | -15.2% | **1,481** | 2,043 | -27.5% |
| computeSwapStep, input ends, token1 | **2,103** | 2,720 | 2,660 | -20.9% | **1,750** | 2,540 | -31.1% |
| computeSwapStep, input ends, token0 | **2,567** | 3,033 | 3,006 | -14.6% | **2,214** | 2,886 | -23.3% |
| computeSwapStep, output to the target, token1 in | **1,744** | 2,114 | 2,087 | -16.4% | **1,391** | 1,967 | -29.3% |
| computeSwapStep, output ends, token1 in | **2,576** | 3,198 | 3,159 | -18.5% | **2,223** | 3,039 | -26.9% |
| computeSwapStep, output ends, token0 in | **2,217** | 2,588 | 2,543 | -12.8% | **1,864** | 2,423 | -23.1% |
| Runtime bytes of the 15 methods | 9,395 | **5,506** | 5,517 | +70.6% | | | |

How to read them:

- † These use CLZ (EIP-7939) and B1 does not.
  [BitMath.lean](formal/V3/BitMath.lean) and `getTickAtSqrtRatio` in
  [TickMath.lean](formal/V3/TickMath.lean) find the highest bit with that one
  opcode, and the original with a binary search of eight steps. So the 75% of
  `mostSignificantBit` is another algorithm on a newer opcode and no measure of
  the compiler. How much of the rows with † is CLZ was not measured apart.
- By itself every method takes less gas than in either build of B1 but
  `getSqrtRatioAtTick` of tick 0, which takes 902 for 797. With the entry that
  row is 0.4% lower, by the entry alone.
- `addDelta` loses by 38 and 86 gas as called, and that is the entry: it is
  the 14th method that Tarn asks for and the 6th of solc's, 319 gas for 186.
  By itself it takes 184 for 279 and 253 for 300.
- The same effect flatters `mulDiv`, which is Tarn's first and solc's 11th: 33
  gas for 296. By itself the product of 512 bits is 0.6% lower and not 32.5%,
  and that of 256 bits 38.4% and not 64.5%.
- The code is 71% longer. A function that others call is written out in each
  of them here, and `mulDiv` is in seven of the 15 methods. solc has it once.
- Every figure here is of the default build, for gas. The one for size is
  [below](#the-build-for-size).

### The build for size

`tarn build --opt size` builds and proves the same source with the fewest bytes.
Code that the methods have in common is there once and is jumped to:

| Osaka | Tarn, default | Tarn, `--opt size` | Against the default | Lower B1 | `--opt size` against B1 |
| --- | ---: | ---: | ---: | ---: | ---: |
| mulDiv, of 256 bits | **203** | 242 | +19.2% | 572 | -57.7% |
| mulDiv, of 512 bits | **552** | 597 | +8.2% | 818 | -27.0% |
| mulDivRoundingUp, of 512 bits | **613** | 721 | +17.6% | 745 | -3.2% |
| mulDiv, too large, reverts | **184** | **184** | 0 | 536 | -65.7% |
| divRoundingUp | **158** | 170 | +7.6% | 277 | -38.6% |
| mostSignificantBit | **195** | 207 | +6.2% | 780 | -73.5% |
| leastSignificantBit | **228** | 240 | +5.3% | 825 | -70.9% |
| getSqrtRatioAtTick, 0 | **1,045** | 1,104 | +5.6% | 1,049 | +5.2% |
| getSqrtRatioAtTick, 60 | **1,109** | 1,288 | +16.1% | 1,231 | +4.6% |
| getSqrtRatioAtTick, -200040 | **1,173** | 1,472 | +25.5% | 1,314 | +12.0% |
| getSqrtRatioAtTick, 524287 | **1,329** | 1,898 | +42.8% | 1,664 | +14.1% |
| getTickAtSqrtRatio, between two ticks | **2,088** | 2,363 | +13.2% | 2,400 | -1.5% |
| getTickAtSqrtRatio, at a tick | **2,084** | 2,329 | +11.8% | 2,382 | -2.2% |
| getNextSqrtPriceFromInput, token0 | **705** | 810 | +14.9% | 1,178 | -31.2% |
| getNextSqrtPriceFromInput, token1 | **480** | 569 | +18.5% | 904 | -37.1% |
| getNextSqrtPriceFromOutput, token0 | **729** | 834 | +14.4% | 1,338 | -37.7% |
| getNextSqrtPriceFromOutput, token1 | **533** | 628 | +17.8% | 938 | -33.0% |
| getAmount0Delta, rounded up | **733** | 838 | +14.3% | 940 | -10.9% |
| getAmount1Delta, rounded up | **583** | 672 | +15.3% | 895 | -24.9% |
| getAmount0Delta, signed | **849** | 992 | +16.8% | 1,107 | -10.4% |
| getAmount1Delta, signed | **675** | 824 | +22.1% | 709 | +16.2% |
| addDelta, more | 503 | 586 | +16.5% | **465** | +26.0% |
| addDelta, less | 572 | 655 | +14.5% | **486** | +34.8% |
| computeSwapStep, input to the target, token1 | **1,811** | 2,014 | +11.2% | 2,220 | -9.3% |
| computeSwapStep, input to the target, token0 | **1,834** | 1,993 | +8.7% | 2,163 | -7.9% |
| computeSwapStep, input ends, token1 | **2,103** | 2,345 | +11.5% | 2,660 | -11.8% |
| computeSwapStep, input ends, token0 | **2,567** | 2,764 | +7.7% | 3,006 | -8.1% |
| computeSwapStep, output to the target, token1 in | **1,744** | 1,920 | +10.1% | 2,087 | -8.0% |
| computeSwapStep, output ends, token1 in | **2,576** | 2,817 | +9.4% | 3,159 | -10.8% |
| computeSwapStep, output ends, token0 in | **2,217** | 2,404 | +8.4% | 2,543 | -5.5% |
| Runtime bytes of the 15 methods | 9,395 | 7,158 | -23.8% | **5,506** | +30.0% |

- 29 of the 30 rows cost more than in the default build, by 5.3% to 42.8%. The
  other one reverts and costs the same.
- Seven rows lose to solc, for two in the default build: `getSqrtRatioAtTick`
  at all four ticks, the signed `getAmount1Delta` and both of `addDelta`. The
  gas is as called, with the entry.
- The code is still 30% longer than solc's.
- So the default is what a pool should have as long as its code fits. What
  could give both is one copy of `mulDiv` for the seven methods that have it,
  with its arguments passed on the stack. That is not there yet. The sharing
  above finds only code that was laid out alike.

To reproduce it, after `make reference`:

```sh
tarn build --opt size
forge test --match-path "test/upstream/Math.t.sol" -vv
```

`make compare` builds the default again before it measures.

### The entries

Gas from the start of the call up to and with the jump to the method, from
`make entry`. Both entries compare the selector with one method after another:
Tarn in the order of `tx_dispatch`, solc in the order of the selectors. Each
method asked for before costs 22 gas, so a row says little but where the method
stands. The two builds of B1 have the same.

| Method | Tarn | B1 |
| --- | ---: | ---: |
| mulDiv | **33** | 296 |
| mulDivRoundingUp | **55** | 98 |
| divRoundingUp | **77** | 164 |
| mostSignificantBit | **99** | 362 |
| leastSignificantBit | **121** | 340 |
| getSqrtRatioAtTick | **143** | 252 |
| getTickAtSqrtRatio | **165** | 230 |
| getNextSqrtPriceFromInput | **187** | 274 |
| getNextSqrtPriceFromOutput | **209** | 381 |
| getAmount0Delta | 231 | **142** |
| getAmount1Delta | 253 | **208** |
| getAmount0Delta, signed | **275** | 318 |
| getAmount1Delta, signed | 297 | **76** |
| addDelta | 319 | **186** |
| computeSwapStep | 353 | **120** |

## What is checked by running

`make compare` sends the same calldata to Tarn's proved bytes and to B1 and
asks for the same end and the same bytes. None differs:

- Eight fuzz tests of 5,000 runs each, with a fixed seed. They cover all 15
  methods, with inputs of every size, prices next to the price of a tick,
  words that are none of their types and calldata that is too short.
- Chosen edges: 14 words in every place of `mulDiv`, every bit by itself, both
  ends of the ticks and of the prices, and steps with a fee of 100% and more.
- `test_mix` counts how many of 1,000 random inputs return, so that answers
  are compared and not reverts alone: 829 of `mulDiv`, 691 and 495 of the two
  next prices, and all of `getAmount0Delta` and `computeSwapStep`.

The functions are those of the `0.8` branch, and so are their reverts. B0 has
other ones where 0.8 checks a sum or a cast.

## What is proved

`tarn build` proves these with axioms `[propext, Quot.sound]` alone:

- `Verified.bytecode`: the runtime computes `dispatch` of Main.lean, for every
  call.
- `Verified.encodedCall`: calldata as Solidity encodes it reaches the method
  with those arguments.

[FullMathProof.lean](formal/FullMathProof.lean) says what the source of
FullMath computes, for all words `a`, `b` and `d`, with the same two axioms:

| Theorem | Says |
| --- | --- |
| `mulDiv_exact` | `mulDiv a b d` returns `a * b / d` rounded down if `d` is not 0 and the quotient is below 2^256. If not it reverts with no data |
| `mulDivRoundingUp_exact` | The same with the quotient rounded up |
| `mulDivRound_exact` | Both, by a flag |

[Spec.lean](formal/Spec.lean) puts the two together, with the same axioms.
`runtime_mulDiv` says that the proved bytes, called with Solidity's encoding of
`mulDiv(a, b, d)` and no value, return `a * b / d` rounded down if `d` is not 0
and that is a word, and otherwise revert with no data. The storage stays as it
was. `make audit` prints what this and `mulDiv_exact` say and rest on.

What this does not cover:

- `runtime_mulDiv` is about calldata as Solidity encodes it. Of any other
  calldata `Verified.bytecode` says that the bytes do what the source does.
- `mulDivRoundingUp` has the theorem about its source and none about the bytes.
- TickMath, SqrtPriceMath, SwapMath, BitMath and LiquidityMath have no theorem
  about their source. That they equal the original is tested, as above, and not
  proved, and nothing is said of how close a price is to `1.0001^tick`.
- Gas is outside the model.

## Time and memory

One process at a time, with `LEAN_NUM_THREADS=1`, on an Apple Silicon Mac with
other work on it. The memory is the peak of the largest process and that of all
together.

| Stage | Time | Peak memory |
| --- | ---: | ---: |
| `tarn build --no-verify` | 133 s | 2,059 / 2,244 MB |
| `tarn build --proof-only` | 224 s | 3,247 / 3,356 MB |
| `lake build +FullMathProof` | 2 s | 1,387 / 1,446 MB |
| `leanchecker --fresh FullMathProof` | 66 s | 1,515 / 1,570 MB |
| `leanchecker --fresh Spec`, with the proof of the bytecode | 292 s | 3,365 / 3,410 MB |
| `tarn audit`, with a fresh replay of all proofs | 286 s | 3,177 / 3,224 MB |

## How the source differs from the Solidity

- `mostSignificantBit`, `leastSignificantBit` and `getTickAtSqrtRatio` find the
  highest bit with CLZ, one opcode of Osaka, where the original has a binary
  search of eight steps. The rows with † above compare the two.
- `mulDiv` finds the high word and tests it as the original does.
  `mulDivRoundingUp` adds the rounding without a branch.
- `getAmount1Delta` shifts the two words of the product by 96 bits where the
  original divides by 2^96 through `mulDiv`.
- `computeSwapStep` and the two functions for the next price share what their
  cases have in common, and pass on in a flag what differs.

### What is there for the compiler

Three things are here because of what Tarn cannot do yet, and not for Uniswap.
None of them is trusted: the theorem is about the source as it stands.

| What | Where | Why, and until when |
| --- | --- | --- |
| `set_option maxRecDepth 1000000 in` before `tx_dispatch` | [Main.lean](formal/Main.lean) | Lets Lean's elaborator recurse as deep as these 15 methods need. By default and at 16,000, which other projects here set, it stops with "maximum recursion depth has been reached". It changes no check of the kernel |
| `once`, a division by 1, in 46 places | [FullMath.lean](formal/FullMath.lean) and three files of `V3/` | **A temporary workaround.** The reader writes a `let` out at each use, and what a checked operation returns has a name. Each stays in the code for 8 gas with its PUSH. All are to go once the reader (`Reader.lean`, `Link.named`) keeps the name of a word |
| The shape of `computeSwapStep` | [SwapMath.lean](formal/V3/SwapMath.lean) | The original has a branch for each kind of step. The proof is cut only at the branches a method begins with, and one `tidyCheck` of that shape took more than 4 GB. So the two kinds share their steps here, and what differs is a flag |

## Reproduce

From the root run `make build lean` once, then here:

```sh
make check      # Build, theorems and the proof about mulDiv. No network
make fetch      # Both baselines, compared with the hashes here
make reference  # B1 from solc 0.8.34, and the sizes
make baseline   # B0 beside B1
make compare    # Tarn beside B1: edges, fuzzed inputs and the gas table
make entry      # The gas of each entry up to the jump to a method
make audit      # `tarn audit` with a fresh replay of the proofs
```

`make reference` needs solc 0.8.34 where svm puts it, or `SOLC=<path>`.

## License and attribution

No source or test of the original is in this repository. `make fetch` downloads
what is named above, compares each file with
[upstream.sha256](reference/upstream.sha256) and puts it where git ignores it.
[Harness.sol](reference/src/Harness.sol) is ours and calls the original's
libraries.
