# Curve StableSwap-NG Math

[Lean contract](src/Main.lean) · [Manifest](Tarn.toml) · [Solidity reference](test/Reference.sol) · [Forge tests](test/CurveStableSwap.t.sol)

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

Each `@[external]` method returns `Pure U256`. Tarn derives the four
selectors, enforces sign extension for `I128` and interprets the `I256`
exponential input as two’s complement. Valid negative indices fail the
unsigned bound against the coin count. Tarn emits `view` in its JSON ABI.
The Solidity reference declares the functions `pure`.

All four methods use `tarn_do`, including the bound proof in the return
value of `exp`.
The pool loops use checked `U256` arithmetic for sums, products, differences
and quotients. The compiler tests the high 128 bits of the square operand
for overflow and combines adjacent checks with identical panic data.
This can do extra arithmetic on a failing path. The first failure still
determines the exact revert bytes. Run `tarn inspect --expanded` to see
the Core operations.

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

Tarn checked 11 proof modules with `Tarn.Kernel.GenArr`. For every call `cd` and account state `own`, `Verified.bytecode`
proves `Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (contract.entry cd.toCall)))`.
This covers dispatch, decoding, arithmetic, returns and reverts in Tarn’s
gasless EVM model. Agreement with Solidity is tested. The theorem does
not establish equivalence to an upstream deployment, convergence of the
real-valued equations, approximation error or sufficient gas.

Runtime SHA-256 is
`e9d5c34a8d87c8f89ca399ba9774816eb1d9098500137ed3beecc932f6ae821a`.
The audit matched all 2,272 bytes, replayed the import closure with
`leanchecker --fresh AuditReplay` and reported exactly `[propext, Quot.sound]`.
The checker rejected both an empty runtime and one starting with `INVALID`.
Forge passed 14 tests, including 512 runs each for five fuzz tests.

## Osaka gas

The 13 equally weighted fixtures use **35,626 gas**, saving **52.0%**
against Solidity via IR (74,150 gas). Each selector comparison emits a
single conditional jump without a loop counter.

Forge measures callee execution with `lastCallGas`, excluding transaction
and caller overhead. The reference uses solc 0.8.30 via IR with 10,000
optimizer runs, targeting Prague. Forge switches execution to Osaka and
asserts the active fork. Deployment measures the gas delta around `CREATE`
with creation bytes already in memory, including code deposit.

| Metric | Tarn | Solidity |
| --- | ---: | ---: |
| Runtime bytes | 2,272 | 2,825 |
| Deployment gas | 487,008 | 597,800 |
| Nine pool calls | 33,990 | 71,782 |
| Four exponential calls | 1,636 | 2,368 |
| **13 fixtures** | **35,626** | **74,150** |

The synthetic pools use 18-decimal balances. The swap adds 10,000 units
to coin zero and solves for the last coin. The withdrawal solves for the
last coin at 99% of D. The total includes the first 13 rows below.
The last two rows check the exponential boundaries.

| Fixture | Tarn | Solidity |
| --- | ---: | ---: |
| USDC/USDT · `get_D` | 1,698 | 2,833 |
| USDC/USDT · `get_y` | 3,022 | 6,565 |
| USDC/USDT · `get_y_D` | 2,963 | 6,415 |
| 3pool 90/5/5 · `get_D` | 4,760 | 9,149 |
| 3pool 90/5/5 · `get_y` | 3,901 | 8,748 |
| 3pool 90/5/5 · `get_y_D` | 4,055 | 9,152 |
| 4pool 40/30/20/10 · `get_D` | 5,368 | 10,556 |
| 4pool 40/30/20/10 · `get_y` | 4,141 | 9,260 |
| 4pool 40/30/20/10 · `get_y_D` | 4,082 | 9,104 |
| `exp(−1e18)` | 409 | 592 |
| `exp(0)` | 409 | 592 |
| `exp(1e18)` | 409 | 592 |
| `exp(100e18)` | 409 | 592 |
| `exp(−41446531673892822313)` | 131 | 269 |
| `exp(135305999368893231588)` | 409 | 592 |

Additional Forge measurements show Tarn / Solidity gas.

| Pool | `get_D` | `get_y` | `get_y_D` |
| --- | ---: | ---: | ---: |
| stETH/ETH | 4,152 / 7,657 | 3,022 / 6,565 | 2,963 / 6,415 |
| 3pool balanced | 1,910 / 3,410 | 3,475 / 7,634 | 3,416 / 7,481 |
| 8 coins | 7,800 / 16,184 | 4,888 / 10,751 | 4,829 / 10,583 |

## Reproduce

From the repository root, with Rust, Lean 4.36.0 and Foundry (tested with
Forge 1.7.1), run

```sh
export LEAN_NUM_THREADS=2 CHECK_JOBS=2 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/curve-stableswap
tarn check
tarn test
tarn build --strict-trials -j 2 --opt-jobs 2
tarn inspect --expanded
tarn verify -j 2
tarn audit --no-cache -j 2
forge test -vv
```

`tarn test` compares the 13 binary calldata fixtures with the Lean entry.
For a fast iteration, use `TARN_FAST=true forge test` immediately after
`tarn test`. The default Forge run deploys the release creation code and
checks the installed runtime against the bytecode file.
