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

The four `View U256` methods lift pure arithmetic. Tarn derives the four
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
determines the exact revert bytes.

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

The [statement](src/Statements.lean) uses the ordered checker to prove
`Verified.bytecode` for every call and initial frame. Strict audit reports
`[propext, Quot.sound]`. The theorem covers dispatch, decoding, arithmetic,
returns and reverts in the gasless EVM model. Forge checks agreement with
Solidity in 14 tests, including 512 runs each for five fuzz tests.

Runtime SHA-256 is
`c4f01529cb35070fc8a6354038e2ea103c0507be693a99e2d72f4939f664b799`.

## Osaka gas

The 13 equally weighted fixtures use **40,095 gas**, up 12.5% from
35,626 and down 45.9% from Solidity via IR (74,150 gas).

Forge measures callee execution with `lastCallGas`, excluding transaction
and caller overhead. The reference uses solc 0.8.30 via IR with 10,000
optimizer runs, targeting Prague. Forge switches execution to Osaka and
asserts the active fork. Deployment measures the gas delta around `CREATE`
with creation bytes already in memory, including code deposit.

| Metric | Tarn | Solidity |
| --- | ---: | ---: |
| Runtime bytes | 2,648 | 2,825 |
| Deployment gas | 562,308 | 597,800 |
| Nine pool calls | 38,511 | 71,782 |
| Four exponential calls | 1,584 | 2,368 |
| **13 fixtures** | **40,095** | **74,150** |

The synthetic pools use 18-decimal balances. The swap adds 10,000 units
to coin zero and solves for the last coin. The withdrawal solves for the
last coin at 99% of D. The total includes the first 13 rows below.
The last two rows check the exponential boundaries.

| Fixture | Tarn | Solidity |
| --- | ---: | ---: |
| USDC/USDT · `get_D` | 1,572 | 2,833 |
| USDC/USDT · `get_y` | 3,511 | 6,565 |
| USDC/USDT · `get_y_D` | 3,444 | 6,415 |
| 3pool 90/5/5 · `get_D` | 4,960 | 9,149 |
| 3pool 90/5/5 · `get_y` | 4,692 | 8,748 |
| 3pool 90/5/5 · `get_y_D` | 4,907 | 9,152 |
| 4pool 40/30/20/10 · `get_D` | 5,576 | 10,556 |
| 4pool 40/30/20/10 · `get_y` | 4,964 | 9,260 |
| 4pool 40/30/20/10 · `get_y_D` | 4,885 | 9,104 |
| `exp(−1e18)` | 396 | 592 |
| `exp(0)` | 396 | 592 |
| `exp(1e18)` | 396 | 592 |
| `exp(100e18)` | 396 | 592 |
| `exp(−41446531673892822313)` | 103 | 269 |
| `exp(135305999368893231588)` | 396 | 592 |

Additional Forge measurements show Tarn / Solidity gas.

| Pool | `get_D` | `get_y` | `get_y_D` |
| --- | ---: | ---: | ---: |
| stETH/ETH | 4,344 / 7,657 | 3,511 / 6,565 | 3,444 / 6,415 |
| 3pool balanced | 1,786 / 3,410 | 4,089 / 7,634 | 4,016 / 7,481 |
| 8 coins | 8,040 / 16,184 | 5,791 / 10,751 | 5,697 / 10,583 |

## Reproduce

From the repository root, with Rust, Lean 4.36.0 and Foundry (tested with
Forge 1.7.1), run

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
cargo build --release --workspace
export PATH="$PWD/target/release:$PATH"
cd benchmarks/curve-stableswap
tarn build
tarn audit --claim Statements.Verified.bytecode --strict-axioms
forge test -vv
```

Forge deploys `out/Witness.hex` and checks the installed code against it.
