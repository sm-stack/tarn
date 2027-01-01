# The pool of Uniswap v3

[Main.lean](src/Main.lean) is a port of `UniswapV3Pool.sol` and its
libraries Tick, TickBitmap, Position and Oracle, from the `0.8` branch at the
commit that [the math](../README.md) names. It has the licence of the original,
[GPL-2.0-or-later](../LICENSE). The math is that of [../src](../src), which
`make sources` copies here, as it is.

## Method routing

The pool implements all 26 mainnet selectors. The router runs 19 methods
directly and forwards the other seven by `DELEGATECALL`. Each facet runs
against the pool's storage.

| Code | Methods |
| --- | --- |
| Router | `swap`, `flash`, `collect`, `snapshotCumulativesInside` and the 15 getters |
| Facet 0 | `mint`, `observe`, `increaseObservationCardinalityNext`, `setFeeProtocol`, `collectProtocol` |
| Facet 1 | `burn`, `initialize` |

The call weights in [Tarn.toml](Tarn.toml) guide the split. They estimate
relative demand. Pools built from the same code can share the two facets.
The constructor checks both code hashes at their expected addresses.

**Deployment differs from Uniswap's factory.** Tarn takes five constructor
arguments (factory, both tokens, fee and tick spacing). The original pool calls
`parameters()` on its deployer. The existing Uniswap factory cannot deploy
this version.

## Size

| | Runtime bytes |
| --- | ---: |
| Tarn, the router with the seven immutable words | 23,043 |
| Tarn, facet 0 | 11,422 |
| Tarn, facet 1 | 11,348 |
| Tarn, all three | 45,813 |
| B1, solc 0.8.34 via IR, 200 runs | **21,097** |
| B1, 2,000 runs | 23,158 |
| B1, 999,999 runs, over the limit of EIP-170 | 28,659 |
| B0, solc 0.7.6, 800 runs, as on mainnet | 22,142 |

Each runtime fits the 24,576-byte EIP-170 limit. The three together use
2.17 times the bytes of B1 at 200 runs. The 23,365-byte creation code includes
a 546-byte constructor and 22,819 bytes of router code. Deployment appends
seven 32-byte immutable words to the router.

The SHA-256 digests below cover the files as written, including the hex
encoding. The router file excludes the deployment-specific immutable words.

| File | SHA-256 |
| --- | --- |
| `out/Witness.hex`, the router | `d72a3d658f241d5378a99969f4f674524d456b639c0e63ba74b10c34f47cb7c4` |
| `out/Facet0.hex` | `4669b7e175b7491594ab99740fad816dae768fa4f0bafc3e7334ffa52cf8cbe8` |
| `out/Facet1.hex` | `e28f178a9c1de016b0aee7cb80a5d0b41d9fb7ba6cd34792ee390705b91b07b5` |
| `out/Creation.hex` | `7386efe6ecf4862632d1beea78f6b040c35380270cefe39ddf552b501c8f7c21` |

`make record` proves the code and only then writes the digests of what it proved
to `proved.sha256`. `make compare` and `make gas` refuse to run without that
file, with other bytes in `out/`, or with other digests here.

## Gas

`make gas` deploys the five pools and sends each the same calls, every call in a
transaction of its own, under Osaka. The gas is that of the call to the pool as
its caller sees it, with what the tokens and the callback spend, which is the
same for all. B0 and B1 are the two originals of [the math](../README.md). Tarn
is the default build, for 200 runs and with a byte at Glamsterdam's price.
**Bold** is the lowest of a row.

| Call | Tarn | B1, 200 runs | B1, 2,000 runs | B1, 999,999 runs | B0 |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation, Tarn router only | 4,653,434 | **4,264,482** | 4,677,373 | 5,779,504 | 4,473,561 |
| initialize | 53,108 | 52,095 | 51,975 | **51,876** | 51,968 |
| mint, around the price | **292,744** | 298,128 | 297,575 | 296,814 | 299,505 |
| mint, again | **103,369** | 109,709 | 109,140 | 108,295 | 111,254 |
| mint, below the price | **139,633** | 143,107 | 142,708 | 142,136 | 144,014 |
| mint, above the price | **139,007** | 142,228 | 141,899 | 141,305 | 143,406 |
| flash | **146,253** | 150,083 | 149,805 | 149,602 | 151,428 |
| swap, within a tick | **73,395** | 76,018 | 75,572 | 74,622 | 78,430 |
| swap, within a tick, exact output | **66,648** | 69,941 | 69,508 | 68,795 | 71,526 |
| setFeeProtocol | 14,176 | 11,896 | 11,869 | **11,812** | 12,037 |
| flash, with a part for the protocol | **99,977** | 103,980 | 103,711 | 103,481 | 105,286 |
| burn, nothing | 96,945 | 96,005 | 95,958 | **95,762** | 96,064 |
| burn, a part | **64,791** | 66,604 | 66,311 | 65,587 | 67,233 |
| collect | **45,348** | 47,427 | 47,320 | 47,086 | 48,106 |
| burn, all | **88,530** | 89,591 | 89,407 | 88,849 | 90,222 |
| collectProtocol | 25,998 | 24,068 | 24,023 | **23,748** | 24,471 |
| increaseObservationCardinalityNext, by 4 | 101,971 | 99,116 | 99,074 | **99,044** | 99,668 |
| snapshotCumulativesInside | **14,456** | 15,990 | 15,957 | 15,843 | 15,806 |
| slot0 | **5,528** | 5,754 | 5,761 | 5,746 | 5,811 |
| liquidity | **5,351** | 5,439 | 5,445 | 5,430 | 5,507 |
| feeGrowthGlobal0X128 | **5,443** | 5,883 | 5,889 | 5,886 | **5,443** |
| feeGrowthGlobal1X128 | **5,436** | 5,553 | 5,559 | 5,556 | 5,467 |
| protocolFees | **5,403** | 5,500 | 5,506 | 5,491 | 5,539 |
| ticks | **12,077** | 12,628 | 12,635 | 12,608 | 12,323 |
| tickBitmap | **5,596** | 5,749 | 5,755 | 5,752 | 5,610 |
| positions | **11,972** | 12,159 | 12,165 | 12,138 | 12,119 |
| observations | **5,550** | 5,638 | 5,644 | 5,629 | 5,735 |
| fee | 3,359 | 3,764 | 3,770 | 3,767 | **3,330** |
| tickSpacing | **3,305** | 3,722 | 3,728 | 3,725 | 3,358 |
| maxLiquidityPerTick | 3,458 | 3,578 | 3,584 | 3,569 | **3,344** |
| token0 | **3,245** | 3,283 | 3,289 | 3,274 | 3,345 |
| token1 | **3,321** | 3,757 | 3,760 | 3,745 | 3,387 |
| factory | **3,277** | 3,713 | 3,716 | 3,701 | 3,343 |
| swap, over 1 tick | **101,578** | 107,875 | 107,319 | 106,136 | 108,638 |
| swap, over 1 tick, back up | **153,387** | 160,383 | 159,767 | 158,568 | 160,591 |
| swap, over 10 ticks | **370,787** | 385,874 | 384,299 | 379,546 | 385,169 |
| swap, over 10 ticks, back up | **343,660** | 361,193 | 359,452 | 354,967 | 360,840 |
| swap, over 20 ticks | **566,717** | 590,870 | 588,274 | 579,963 | 588,474 |
| swap, over 20 ticks, back up | **570,860** | 600,008 | 596,990 | 588,875 | 598,970 |
| swap, over 30 ticks | **796,857** | 829,871 | 826,256 | 814,385 | 825,897 |
| swap, over 30 ticks, back up | **798,100** | 838,933 | 834,625 | 822,872 | 837,226 |
| swap, exact output of 30e15 | **193,647** | 205,052 | 204,004 | 201,369 | 204,553 |
| observe, now | 14,193 | 12,577 | 12,461 | 12,371 | **11,813** |
| observe, one time between two observations | 41,399 | 40,064 | 39,753 | 39,542 | **38,324** |
| observe, five times | 76,357 | 75,122 | 73,966 | 73,105 | **68,260** |
| swap, amount 0, reverts | **3,517** | 3,770 | 3,746 | 3,707 | 3,834 |
| observe, too long ago, reverts | 17,602 | 17,544 | 17,385 | 17,298 | **16,482** |
| mint, nothing, reverts | 11,491 | 8,973 | 8,955 | 8,907 | **8,793** |
| mint, off the spacing, reverts | 116,044 | 115,727 | 115,508 | **115,178** | 115,803 |
| burn, more than is there, reverts | 22,397 | 21,878 | 21,846 | 21,663 | **21,657** |
| initialize, again, reverts | 8,138 | 6,041 | 6,041 | 6,014 | **5,659** |

- Tarn used less gas than B1 at 200 runs on 37 of 50 calls. It was cheapest
  outright on 34 and tied B0 on `feeGrowthGlobal0X128`.
- All 11 successful swaps ran in the router and cost less than all four
  baselines. Against B1 at 200 runs, the savings ranged from 2,623 gas within
  a tick to 40,833 gas crossing 30 ticks on the way back up.
- All 13 calls that cost more than B1 at 200 runs went through a facet.
  These calls pay for a cold account access and copying arguments and results.
  The largest difference was 2,855 gas for `increaseObservationCardinalityNext`.
- Creation gas measures `CREATE` with constructor arguments appended only for
  Tarn. B0 and B1 read the parameters from their deployer. The Tarn figure
  covers the router alone. Deploying the two shared facets costs
  another 4,554,000 gas for code deposit at 200 gas per byte, before execution
  and transaction costs.

## Differential tests

`make compare` runs the same calls against Tarn and B1 at 200 runs from the
same initial state. The tests compare return or revert data, pool and token
events, callback input and every storage slot written by either implementation.
All 20 fixed tests and one fuzz test passed. The latter ran 500 sequences of
up to 16 calls with a fixed seed. The separate gas test covers all 26 methods.

The fixed tests cover price ranges, swaps across ticks and to both ends,
observation interpolation, token response variations, callbacks, delegated
calls and a timestamp wrap past 2^32 seconds.

B0 has other reverts where 0.8 checks a sum or a cast, so only its gas is
compared.

## What is proved

[Statements.lean](src/Statements.lean) checks that the runtime and constructor
theorems depend only on `[propext, Quot.sound]`.

- `split` uses `Bundled.bytecode` to prove that the router and facets implement
  `dispatch` for every padded call, initial state and response from tokens and
  callbacks. It assumes the router and seven immutable words at the pool address
  and the two facet runtimes at their specified addresses.
- `Created.bytecode` proves that creation checks both facet hashes and implements
  `create`. It returns the router with its immutable words and reverts if a facet
  is missing or has the wrong code hash.

[Spec.lean](src/Spec.lean) proves that the oracle's single epoch adjustment
agrees with the original `Oracle.lte` for a 32-bit clock. This avoids a redundant
branch in the observation loop. The file also proves four properties of the
source and lifts them to the deployed code.

- `runtime_guarded` proves that a committed call preserves the state of a
  locked pool with a price.
- `runtime_initialize_once` proves that `initialize` reverts on a pool with a price.
- `runtime_owner_only` rules out a committed `setFeeProtocol` or `collectProtocol`
  when no static call returns the sender's address as its first word.
- `runtime_slot0` proves that a valid `slot0` call returns seven words, with the
  price first, and preserves state.

The proofs relate the emitted code to Main.lean. Agreement with Solidity is
tested. The theorems do not establish the correctness of swap or position
amounts, solvency or the ABI encoding of every call. Gas is outside the model.

## Reproduce

Run `make build` from the repository root. In this directory, run the following
with Lean on one thread and two search workers. Fetching the Solidity references
requires network access on the first run.

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make check
make gas
make compare
../../../target/release/tarn audit
```

`make check` copies the math sources, builds the pool, checks the runtime and
creation proofs, builds the four claims and verifies the digests and storage
layout. `make audit` additionally reports the claims and replays Spec.

## Measured build and verification

| Step | Wall time | Peak RSS per process (KiB) |
| --- | ---: | ---: |
| `tarn build --no-verify` | 1h 04m 19s | 1,908,720 |
| `tarn build --proof-only` | 37m 59s | 3,190,864 |
| `tarn audit` | 1h 19m 56s | 3,224,880 |

The proof-only timing used a warm cache for Main, the router proof data
and its first two shards. The audit rebuilt all 96 shards and replayed
the proofs in a fresh kernel. The path dependency on Tarn used the local
library build.
