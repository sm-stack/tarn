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

All four methods use `adder_do`, including the bound proof in the return
value of `exp`.
The pool loops use checked `U256` arithmetic for sums, products, differences
and quotients. The compiler tests the high 128 bits of the square operand
for overflow and combines adjacent checks with identical panic data.
This can do extra arithmetic on a failing path. The first failure still
determines the exact revert bytes. Run `adder inspect --expanded` to see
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

Adder checked 11 proof modules with `Adder.Kernel.GenArr`. For every call `cd`, `Verified.bytecode`
proves `Adder.Runs cd Verified.code (Adder.Outcome.of (contract.entry cd))`.
This covers dispatch, decoding, arithmetic, returns and reverts in Adder’s
gasless EVM model. Agreement with Solidity is tested. The theorem does
not establish equivalence to an upstream deployment, convergence of the
real-valued equations, approximation error or sufficient gas.

Runtime SHA-256 is
`413c7ae2e2e064197771e8316cc113a5de118dae988915af4febef81291858da`.
The audit matched all 2,553 bytes, replayed the import closure with
`leanchecker --fresh AuditReplay` and reported exactly `[propext, Quot.sound]`.
The checker rejected both an empty runtime and one starting with `INVALID`.
Forge passed 14 tests, including 512 runs each for five fuzz tests.

## Osaka gas

The 13 equally weighted fixtures use **38,139 gas**, down from **38,831**
at `5c0ed95` (1.78% less). All nine pool calls improved, saving 692 gas
in total. The four exponential calls are unchanged. Solidity via IR uses
**74,150 gas**, so Adder saves **48.6%** overall.

The total includes USDC/USDT, 3pool 90/5/5, 4pool and the first four
exponential inputs below. The other rows are additional Forge measurements.
Relative to `cc0e8c8`, valid `exp` calls cost 3 extra gas each and the
lower cutoff costs 76 extra gas. DX-8C5 tracks the known dispatch issue
with zero- and one-turn loops. The `exp` source is unchanged.

Forge measures callee execution with `lastCallGas`, excluding transaction
and caller overhead. The reference uses solc 0.8.30 via IR with 10,000
optimizer runs, targeting Prague. Forge switches execution to Osaka and
asserts the active fork. Deployment measures the gas delta around `CREATE`
with creation bytes already in memory, including code deposit.

| Metric | Adder at `5c0ed95` | Current Adder | Solidity |
| --- | ---: | ---: | ---: |
| Runtime bytes | 2,570 | 2,553 | 2,825 |
| Deployment gas | 546,689 | 543,283 | 597,800 |
| Nine pool calls | 36,839 | 36,147 | 71,782 |
| Four exponential calls | 1,992 | 1,992 | 2,368 |
| **13 fixtures** | **38,831** | **38,139** | **74,150** |

Each pool cell shows **`5c0ed95` → current Adder / Solidity** gas.
These are synthetic pools with 18-decimal balances. The swap adds 10,000
units to coin zero and solves for the last coin. The withdrawal solves
for the last coin at 99% of D.

| Pool | `get_D` | `get_y` | `get_y_D` |
| --- | ---: | ---: | ---: |
| USDC/USDT | 1,927 → 1,880 / 2,833 | 3,330 → 3,301 / 6,565 | 3,271 → 3,221 / 6,415 |
| stETH/ETH | 4,429 → 4,334 / 7,657 | 3,330 → 3,301 / 6,565 | 3,271 → 3,221 / 6,415 |
| 3pool balanced | 2,148 → 2,092 / 3,410 | 3,813 → 3,754 / 7,634 | 3,754 → 3,674 / 7,481 |
| 3pool 90/5/5 | 5,073 → 4,942 / 9,149 | 4,219 → 4,180 / 8,748 | 4,363 → 4,313 / 9,152 |
| 4pool 40/30/20/10 | 5,717 → 5,550 / 10,556 | 4,499 → 4,420 / 9,260 | 4,440 → 4,340 / 9,104 |
| 8 coins | 8,293 → 7,982 / 16,184 | 5,416 → 5,167 / 10,751 | 5,357 → 5,087 / 10,583 |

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
