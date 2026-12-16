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

All results are `uint256`. Adder’s typed decoder at this revision lacks
signed arguments, so `dispatchMay!` derives selectors from the signatures
above. For a valid nonnegative `int128` index the high 129 bits must be zero.
The exponential interprets all 256 bits as two’s complement. Adder emits
`view` in its JSON ABI. The Solidity reference declares the functions `pure`.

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
proves `Adder.Runs cd Verified.code (Adder.Outcome.of (stableSwap cd))`.
This covers dispatch, decoding, arithmetic, returns and reverts in Adder’s
gasless EVM model. Agreement with Solidity is tested. The theorem does
not establish equivalence to an upstream deployment, convergence of the
real-valued equations, approximation error or sufficient gas.

Runtime SHA-256 is
`c57d4585c953fcfbd07281dc1a719dba6b1dd0f8171060aca63da2c206800eaa`.
The audit matched all 3,658 bytes, replayed the import closure with
`leanchecker --fresh AuditReplay` and reported exactly `[propext, Quot.sound]`.
The checker rejected both an empty runtime and one starting with `INVALID`.
Forge passed 14 tests, including 512 runs each for five fuzz tests.

## Osaka gas

The 13 equally weighted fixtures cost **49,283 gas in Adder and 74,150 in
Solidity** (33.5% less for Adder). The fixtures cover USDC/USDT, 90/5/5
3pool, 4pool and the first four exponential inputs below. The other rows
are additional Forge measurements. Adder saved 23.5–38.0% on the pool calls
and cost more on every exponential call.

Forge measures callee execution with `lastCallGas`, excluding transaction
and caller overhead. The reference uses solc 0.8.30 via IR with 10,000
optimizer runs, targeting Prague. Forge switches execution to Osaka and
asserts the active fork. Deployment measures the gas delta around `CREATE`
with creation bytes already in memory, including code deposit.

| Metric | Adder | Solidity |
| --- | ---: | ---: |
| Runtime bytes | 3,658 | 2,825 |
| Deployment gas | 764,574 | 597,800 |

Each pool cell shows **Adder / Solidity** gas. These are synthetic pools
with 18-decimal balances. The swap adds 10,000 units to coin zero and solves
for the last coin. The withdrawal solves for the last coin at 99% of D.

| Pool | `get_D` | `get_y` | `get_y_D` |
| --- | ---: | ---: | ---: |
| USDC/USDT | 2,166 / 2,833 | 4,171 / 6,565 | 4,180 / 6,415 |
| stETH/ETH | 5,490 / 7,657 | 4,171 / 6,565 | 4,180 / 6,415 |
| 3pool balanced | 2,435 / 3,410 | 4,799 / 7,634 | 4,805 / 7,481 |
| 3pool 90/5/5 | 6,275 / 9,149 | 5,421 / 8,748 | 5,753 / 9,152 |
| 4pool 40/30/20/10 | 7,060 / 10,556 | 5,743 / 9,260 | 5,746 / 9,104 |
| 8 coins | 10,200 / 16,184 | 6,675 / 10,751 | 6,656 / 10,583 |

| `exp` input (raw signed integer) | Adder | Solidity |
| --- | ---: | ---: |
| −1000000000000000000 | 692 | 592 |
| 0 | 692 | 592 |
| 1000000000000000000 | 692 | 592 |
| 100000000000000000000 | 692 | 592 |
| −41446531673892822313 | 329 | 269 |
| 135305999368893231588 | 692 | 592 |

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
