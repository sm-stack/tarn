# Curve StableSwap-NG Math

[Lean contract](src/Main.lean) · [Manifest](Adder.toml) · [Solidity reference](test/Reference.sol) · [Forge tests](test/CurveStableSwap.t.sol)

This benchmark implements four pure calculations in one Osaka runtime.
The specification target is [Curve StableSwap-NG at
`3332cd44656ec64b3c048885e1dd71955254b262`](https://github.com/curvefi/stableswap-ng/tree/3332cd44656ec64b3c048885e1dd71955254b262).
Both implementations were written from the math specification and
[Remco Bloemen’s MIT-licensed exponential approximation](https://xn--2-umb.com/22/exp-ln).
No Curve or Snekmate Vyper source is included. See [LICENSE](LICENSE).

| Function | Selector | Result |
| --- | --- | --- |
| `get_y(int128,int128,uint256,uint256[],uint256,uint256,uint256)` | `0xaa3ded9b` | Output coin balance after replacing the input balance |
| `get_D(uint256[],uint256,uint256)` | `0x50e7277d` | Invariant of the supplied balances |
| `get_y_D(uint256,int128,uint256[],uint256,uint256)` | `0x7982c340` | Remaining balance at a target invariant |
| `exp(int256)` | `0xe46751e3` | Natural exponential in 18-decimal fixed point |

Each `@[external]` method returns `View U256`. Adder derives the four
selectors, enforces sign extension for `I128` and interprets the `I256`
exponential input as two’s complement. Valid negative indices fail the
unsigned bound against the coin count. Adder emits `view` in its JSON ABI.
The Solidity reference declares the functions `pure`.

The entire contract uses `set_option adder.coreOnly true`. All four methods
use `adder_do`, including the bound proof in the return value of `exp`.
The reader translates these operations directly to `Ap`. In `solveY`, the balance
loop checks the sum and product as `U256` operations and uses `require!`
for the denominator. Failure stops the turn immediately. The Newton
loop checks the high half of `y` before using its square and breaks on
convergence. Run `adder inspect --expanded` to see the Core operations.

## Input and failure rules

- Balances use common units. Amplification includes the precision factor
  of 100. Arrays hold at most eight words. This benchmark requires
  `n == xp.length` for `get_D`, including the empty and singleton cases.
  Both balance solvers use the first `n <= xp.length` entries.
- Newton iteration stops at an absolute change of at most one unit and
  reverts after 255 unsuccessful steps. The invariant of an all-zero
  array is zero. Integer division truncates at each specified step.
- `exp` returns zero through −41446531673892822313 and reverts from
  135305999368893231589. Range reduction uses signed division and the
  (6,7) rational uses arithmetic shifts before the final unsigned scaling.
- Forge compares exact return and revert bytes. Arithmetic
  errors use Solidity panic codes `0x11` and `0x12`. Other failures revert
  with empty data. Both enforce aligned array tails beyond the entire head,
  allow gaps and trailing bytes, and reject nonzero call value.

## Verification boundary

Adder checked 12 proof modules with `Adder.Kernel.GenArr`. For every call `cd`, `Verified.bytecode`
proves `Adder.Runs cd Verified.code (Adder.Outcome.of (contract.entry cd))`.
This covers dispatch, decoding, arithmetic, returns and reverts in Adder’s
gasless EVM model. Agreement with Solidity is tested. The theorem does
not establish equivalence to an upstream deployment, convergence of the
real-valued equations, approximation error or sufficient gas.

Runtime SHA-256 is
`5ad6c9063064311150429fd1d71f23b14200d4d5aae6d538b08b80c9cbe94376`.
The audit matched all 2,570 bytes, replayed the import closure with
`leanchecker --fresh AuditReplay` and reported exactly `[propext, Quot.sound]`.
The checker rejected both an empty runtime and one starting with `INVALID`.
Forge passed 14 tests, including 512 runs each for five fuzz tests.

## Osaka gas

The 13 equally weighted fixtures use **38,831 gas**, down from **42,064**
at `cc0e8c8` (7.69% less). Solidity via IR uses **74,150 gas**, so Adder
saves **47.6%** overall. All nine pool calls improved and cost 32.0–52.3%
less than Solidity. The four exponential fixtures cost 3 more gas each.

The total includes USDC/USDT, 3pool 90/5/5, 4pool and the first four
exponential inputs below. The other rows are additional Forge measurements.
The lower cutoff returns zero and costs 76 more gas than at `cc0e8c8`.

Forge measures callee execution with `lastCallGas`, excluding transaction
and caller overhead. The reference uses solc 0.8.30 via IR with 10,000
optimizer runs, targeting Prague. Forge switches execution to Osaka and
asserts the active fork. Deployment measures the gas delta around `CREATE`
with creation bytes already in memory, including code deposit.

| Metric | Adder at `cc0e8c8` | Current Adder | Solidity |
| --- | ---: | ---: | ---: |
| Runtime bytes | 3,459 | 2,570 | 2,825 |
| Deployment gas | 724,724 | 546,689 | 597,800 |
| Nine pool calls | 40,084 | 36,839 | 71,782 |
| Four exponential calls | 1,980 | 1,992 | 2,368 |
| **13 fixtures** | **42,064** | **38,831** | **74,150** |

Each pool cell shows **previous Adder → current Adder / Solidity** gas.
These are synthetic pools with 18-decimal balances. The swap adds 10,000
units to coin zero and solves for the last coin. The withdrawal solves
for the last coin at 99% of D.

| Pool | `get_D` | `get_y` | `get_y_D` |
| --- | ---: | ---: | ---: |
| USDC/USDT | 2,126 → 1,927 / 2,833 | 3,421 → 3,330 / 6,565 | 3,341 → 3,271 / 6,415 |
| stETH/ETH | 5,345 → 4,429 / 7,657 | 3,421 → 3,330 / 6,565 | 3,341 → 3,271 / 6,415 |
| 3pool balanced | 2,381 → 2,148 / 3,410 | 3,947 → 3,813 / 7,634 | 3,866 → 3,754 / 7,481 |
| 3pool 90/5/5 | 6,074 → 5,073 / 9,149 | 4,409 → 4,219 / 8,748 | 4,574 → 4,363 / 9,152 |
| 4pool 40/30/20/10 | 6,803 → 5,717 / 10,556 | 4,709 → 4,499 / 9,260 | 4,627 → 4,440 / 9,104 |
| 8 coins | 9,719 → 8,293 / 16,184 | 5,633 → 5,416 / 10,751 | 5,537 → 5,357 / 10,583 |

| `exp` input (raw signed integer) | Adder at `cc0e8c8` | Current Adder | Solidity |
| --- | ---: | ---: | ---: |
| −1000000000000000000 | 495 | 498 | 592 |
| 0 | 495 | 498 | 592 |
| 1000000000000000000 | 495 | 498 | 592 |
| 100000000000000000000 | 495 | 498 | 592 |
| −41446531673892822313 | 144 | 220 | 269 |
| 135305999368893231588 | 495 | 498 | 592 |

## Reproduce

From the repository root, with Rust, Lean 4.36.0 and Foundry (tested with
Forge 1.7.1), run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/curve-stableswap
adder check
adder test
adder build --strict-trials -j 2 --opt-jobs 2
adder inspect --expanded
adder verify -j 2
adder audit --no-cache -j 2
forge test -vv
```

`adder test` compares the 13 binary calldata fixtures with the Lean entry.
For a fast iteration, use `ADDER_FAST=true forge test` immediately after
`adder test`. The default Forge run deploys the release creation code and
checks the installed runtime against the bytecode file.
