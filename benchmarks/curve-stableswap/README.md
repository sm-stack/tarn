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

The solvers use `View` loops with wrapping word lanes. In this compiler
version, a scalar loop under a selector branch cannot throw directly.
Each loop carries the first panic code to its exit, preserving Solidity’s
evaluation order. Outside the loops, Lean checks by `rfl` that the two
constant-payload arithmetic helpers equal `Checked.mul` and `Checked.add`.
This keeps the scalar lowering path and avoids running other methods’
loops on an unrelated call.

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

Adder checked 11 proof modules. For every call `cd`, `Verified.bytecode`
proves `Adder.Runs cd Verified.code (Adder.Outcome.of (contract.entry cd))`.
This covers dispatch, decoding, arithmetic, returns and reverts in Adder’s
gasless EVM model. Agreement with Solidity is tested. The theorem does
not establish equivalence to an upstream deployment, convergence of the
real-valued equations, approximation error or sufficient gas.

Runtime SHA-256 is
`2033af5b31efad01ffdbc1e5360a68fd0299e502c6313f1ae6671c00dd61b786`.
The audit matched all 3,459 bytes, replayed the import closure with
`leanchecker --fresh AuditReplay` and reported exactly `[propext, Quot.sound]`.
The checker rejected both an empty runtime and one starting with `INVALID`.
Forge passed 14 tests, including 512 runs each for five fuzz tests.

## Osaka gas

The 13 equally weighted fixtures use **42,064 gas**, down from **48,570**
at `021c476` (13.4% less). Solidity via IR uses **74,150 gas**, so Adder saves
**43.3%** overall. Every fixture improved over the previous Adder runtime.
The nine pool calls cost 25.0–50.0% less than Solidity.

The total includes USDC/USDT, 3pool 90/5/5, 4pool and the first four
exponential inputs below. The other rows are additional Forge measurements.

Forge measures callee execution with `lastCallGas`, excluding transaction
and caller overhead. The reference uses solc 0.8.30 via IR with 10,000
optimizer runs, targeting Prague. Forge switches execution to Osaka and
asserts the active fork. Deployment measures the gas delta around `CREATE`
with creation bytes already in memory, including code deposit.

| Metric | Adder at `021c476` | Current Adder | Solidity |
| --- | ---: | ---: | ---: |
| Runtime bytes | 3,663 | 3,459 | 2,825 |
| Deployment gas | 765,574 | 724,724 | 597,800 |
| Nine pool calls | 46,362 | 40,084 | 71,782 |
| Four exponential calls | 2,208 | 1,980 | 2,368 |
| **13 fixtures** | **48,570** | **42,064** | **74,150** |

Each pool cell shows **previous Adder → current Adder / Solidity** gas.
These are synthetic pools with 18-decimal balances. The swap adds 10,000
units to coin zero and solves for the last coin. The withdrawal solves
for the last coin at 99% of D.

| Pool | `get_D` | `get_y` | `get_y_D` |
| --- | ---: | ---: | ---: |
| USDC/USDT | 2,149 → 2,126 / 2,833 | 4,191 → 3,421 / 6,565 | 4,126 → 3,341 / 6,415 |
| stETH/ETH | 5,473 → 5,345 / 7,657 | 4,191 → 3,421 / 6,565 | 4,126 → 3,341 / 6,415 |
| 3pool balanced | 2,418 → 2,381 / 3,410 | 4,819 → 3,947 / 7,634 | 4,751 → 3,866 / 7,481 |
| 3pool 90/5/5 | 6,258 → 6,074 / 9,149 | 5,441 → 4,409 / 8,748 | 5,699 → 4,574 / 9,152 |
| 4pool 40/30/20/10 | 7,043 → 6,803 / 10,556 | 5,763 → 4,709 / 9,260 | 5,692 → 4,627 / 9,104 |
| 8 coins | 10,183 → 9,719 / 16,184 | 6,695 → 5,633 / 10,751 | 6,602 → 5,537 / 10,583 |

| `exp` input (raw signed integer) | Adder at `021c476` | Current Adder | Solidity |
| --- | ---: | ---: | ---: |
| −1000000000000000000 | 552 | 495 | 592 |
| 0 | 552 | 495 | 592 |
| 1000000000000000000 | 552 | 495 | 592 |
| 100000000000000000000 | 552 | 495 | 592 |
| −41446531673892822313 | 189 | 144 | 269 |
| 135305999368893231588 | 552 | 495 | 592 |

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
adder build -j 2 --opt-jobs 2
adder inspect
adder verify -j 2
adder audit -j 2
forge test -vv
```

`adder test` compares the 13 binary calldata fixtures with the Lean entry.
For a fast iteration, use `ADDER_FAST=true forge test` immediately after
`adder test`. The default Forge run deploys the release creation code and
checks the installed runtime against the bytecode file.
