# Morpho Blue beside the original

27 of the 28 selectors of [Morpho Blue](https://github.com/morpho-org/morpho-blue)
(Morpho Labs), under GPL-2.0-or-later. `extSloads(bytes32[])` is excluded, as
a method of Tarn returns no array, so the sizes below compare a contract with
one method less than solc's. The licence is that of the original and not of
this repository: see [LICENSE](LICENSE).

[Main.lean](formal/Main.lean) is the contract in Lean, with the checks, their
order, the arithmetic, the calls, the events and the revert strings of the
original. The compiler proves that the bytecode computes that source, and
[Spec.lean](formal/Spec.lean) proves what the source keeps: a market never owes
more than it was supplied with. The contracts that it calls may answer anything
and may call Morpho again, to any depth. That this is the only way in which they
change Morpho's storage is [an assumption](#what-is-proved), and so is that the
hashes at hand do not collide.

## Results

Gas of one call, before refunds, less that of the same transaction to a code
that is only STOP. The tokens, the oracle and the rate model are the same
[mocks](reference/Mocks.sol) for every build, and their gas is in the figures.
A creation is the whole transaction. **Bold** is the lowest of a row. The last
column compares Tarn with the cheapest of the three builds of the original:

- solc 0.8.19 via IR for Paris with 999,999 runs, as upstream builds it.
- solc 0.8.34 via IR with 200 and with 999,999 runs. This is a copy with
  another pragma.

None has metadata, as Tarn writes none.

Tarn is built with `opt = "size"`. Its default, `opt = "gas"`, gives 30,963
bytes, more than the 24,576 that EIP-170 allows, so that build cannot be
deployed and has no column.

| Osaka | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation transaction | 4,459,810 | 3,434,706 | **2,838,328** | 3,739,896 | +57.1% |
| supply, assets | **73,398** | 77,531 | 78,811 | 78,135 | -5.3% |
| supply, assets, with a fee | **98,465** | 103,418 | 104,970 | 104,174 | -4.8% |
| supply, assets, same block | **34,392** | 37,378 | 38,238 | 37,845 | -8.0% |
| supply, shares | **73,472** | 77,690 | 78,966 | 78,288 | -5.4% |
| supply, with a callback | **78,122** | 82,400 | 83,733 | 83,042 | -5.2% |
| withdraw, assets | **73,373** | 78,271 | 79,734 | 78,999 | -6.3% |
| withdraw, assets, same block | **36,503** | 40,117 | 41,160 | 40,708 | -9.0% |
| withdraw, shares, for another | **75,553** | 80,403 | 81,872 | 81,127 | -6.0% |
| borrow, assets | **80,981** | 87,688 | 89,507 | 88,599 | -7.6% |
| borrow, assets, same block | **44,237** | 49,534 | 50,933 | 50,308 | -10.7% |
| borrow, shares, for another | **83,193** | 89,805 | 91,645 | 90,727 | -7.4% |
| repay, assets | **73,621** | 77,494 | 78,687 | 77,953 | -5.0% |
| repay, shares, all | **73,724** | 77,653 | 78,848 | 78,112 | -5.1% |
| repay, with a callback | **78,345** | 82,386 | 83,612 | 82,871 | -4.9% |
| supplyCollateral | **28,275** | 30,126 | 30,551 | 30,251 | -6.1% |
| supplyCollateral, first | **45,375** | 47,226 | 47,651 | 47,351 | -3.9% |
| withdrawCollateral | **79,851** | 85,184 | 86,248 | 85,522 | -6.3% |
| withdrawCollateral, no debt | **72,249** | 76,599 | 77,447 | 76,804 | -5.7% |
| liquidate, collateral | **103,333** | 108,329 | 110,126 | 109,130 | -4.6% |
| liquidate, shares | **102,848** | 108,037 | 109,887 | 108,895 | -4.8% |
| liquidate, with bad debt | **104,750** | 111,436 | 114,061 | 112,793 | -6.0% |
| flashLoan | **28,367** | 30,961 | 31,344 | 31,137 | -8.4% |
| accrueInterest | **46,452** | 48,258 | 48,720 | 48,350 | -3.7% |
| accrueInterest, with a fee | **71,559** | 74,138 | 74,872 | 74,382 | -3.5% |
| accrueInterest, same block | **2,865** | 3,283 | 3,325 | 3,238 | -11.5% |
| createMarket | **172,107** | 173,668 | 174,147 | 173,799 | -0.9% |
| createMarket, no rate model | **120,460** | 121,629 | 121,975 | 121,714 | -1.0% |
| setAuthorization | **24,821** | 25,690 | 25,784 | 25,711 | -3.4% |
| setAuthorizationWithSig | **35,229** | 36,634 | 36,954 | 36,753 | -3.8% |
| setFee | **50,086** | 52,902 | 53,464 | 53,028 | -5.3% |
| setFeeRecipient | **8,696** | 9,412 | 9,527 | 9,440 | -7.6% |
| setOwner | **6,564** | 6,750 | 6,839 | 6,776 | -2.8% |
| enableIrm | **25,839** | 26,396 | 26,490 | 26,427 | -2.1% |
| enableLltv | **25,720** | 26,347 | 26,444 | 26,399 | -2.4% |
| owner | **2,481** | 2,676 | 2,692 | 2,674 | -7.2% |
| feeRecipient | 2,444 | 2,412 | 2,431 | **2,410** | +1.4% |
| position | **4,746** | 5,045 | 5,080 | 5,041 | -5.9% |
| market | 6,966 | 6,929 | 6,966 | **6,927** | +0.6% |
| idToMarketParams | 11,019 | 10,963 | 11,009 | **10,958** | +0.6% |
| isIrmEnabled | **2,593** | 2,980 | 3,011 | 2,978 | -12.9% |
| isLltvEnabled | **2,528** | 2,814 | 2,815 | 2,812 | -10.1% |
| isAuthorized | **2,671** | 2,810 | 2,857 | 2,806 | -4.8% |
| nonce | **2,550** | 2,687 | 2,715 | 2,685 | -5.0% |
| DOMAIN_SEPARATOR | 354 | 281 | 282 | **279** | +26.9% |
| supply, no such market, reverts | **3,023** | 3,913 | 4,054 | 3,964 | -22.7% |
| withdraw, by a stranger, reverts | **5,223** | 6,443 | 6,727 | 6,559 | -18.9% |
| withdraw, more than is there, reverts | **49,355** | 52,209 | 53,121 | 52,650 | -5.5% |
| borrow, over the limit, reverts | **60,485** | 65,997 | 67,460 | 66,666 | -8.4% |
| liquidate, a healthy position, reverts | **58,123** | 60,131 | 60,843 | 60,351 | -3.3% |
| setAuthorizationWithSig, forged, reverts | **26,261** | 27,676 | 27,834 | 27,697 | -5.1% |
| setOwner, by a stranger, reverts | **2,580** | 2,738 | 2,699 | 2,660 | -3.0% |

Under Glamsterdam the reverts before a write and the views cost what they do
under Osaka, and its table leaves them out.

| Glamsterdam | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation transaction | 31,662,574 | 24,387,018 | **20,035,522** | 26,583,732 | +58.0% |
| supply, assets | **205,418** | 209,551 | 210,831 | 210,155 | -2.0% |
| supply, assets, with a fee | **318,505** | 323,458 | 325,010 | 324,214 | -1.5% |
| supply, assets, same block | **63,692** | 66,678 | 67,538 | 67,145 | -4.5% |
| supply, shares | **205,492** | 209,710 | 210,986 | 210,308 | -2.0% |
| supply, with a callback | **210,642** | 214,920 | 216,253 | 215,562 | -2.0% |
| withdraw, assets | **205,393** | 210,291 | 211,754 | 211,019 | -2.3% |
| withdraw, assets, same block | **65,803** | 69,417 | 70,460 | 70,008 | -5.2% |
| withdraw, shares, for another | **207,573** | 212,423 | 213,892 | 213,147 | -2.3% |
| borrow, assets | **213,401** | 220,108 | 221,927 | 221,019 | -3.0% |
| borrow, assets, same block | **73,937** | 79,234 | 80,633 | 80,008 | -6.7% |
| borrow, shares, for another | **215,613** | 222,225 | 224,065 | 223,147 | -3.0% |
| repay, assets | **205,641** | 209,514 | 210,707 | 209,973 | -1.8% |
| repay, shares, all | **205,744** | 209,673 | 210,868 | 210,132 | -1.9% |
| repay, with a callback | **210,865** | 214,906 | 216,132 | 215,391 | -1.9% |
| supplyCollateral | **50,375** | 52,226 | 52,651 | 52,351 | -3.5% |
| supplyCollateral, first | **148,295** | 150,146 | 150,571 | 150,271 | -1.2% |
| withdrawCollateral | **212,271** | 217,604 | 218,668 | 217,942 | -2.5% |
| withdrawCollateral, no debt | **204,269** | 208,619 | 209,467 | 208,824 | -2.1% |
| liquidate, collateral | **250,653** | 255,649 | 257,446 | 256,450 | -2.0% |
| liquidate, shares | **250,168** | 255,357 | 257,207 | 256,215 | -2.0% |
| liquidate, with bad debt | **252,070** | 258,756 | 261,381 | 260,113 | -2.6% |
| flashLoan | **43,867** | 46,461 | 46,844 | 46,637 | -5.6% |
| accrueInterest | **156,372** | 158,178 | 158,640 | 158,270 | -1.1% |
| accrueInterest, with a fee | **269,499** | 272,078 | 272,812 | 272,322 | -0.9% |
| createMarket | **788,047** | 790,008 | 790,487 | 790,139 | -0.2% |
| createMarket, no rate model | **560,060** | 561,629 | 561,975 | 561,714 | -0.3% |
| setAuthorization | **112,841** | 113,710 | 113,804 | 113,731 | -0.8% |
| setAuthorizationWithSig | **130,349** | 131,854 | 132,174 | 131,973 | -1.1% |
| setFee | **160,006** | 162,822 | 163,384 | 162,948 | -1.7% |
| setFeeRecipient | **15,896** | 16,612 | 16,727 | 16,640 | -4.3% |
| setOwner | **13,764** | 13,950 | 14,039 | 13,976 | -1.3% |
| enableIrm | **113,859** | 114,416 | 114,510 | 114,447 | -0.5% |
| enableLltv | **113,740** | 114,367 | 114,464 | 114,419 | -0.5% |
| withdraw, more than is there, reverts | **61,355** | 64,209 | 65,121 | 64,650 | -4.4% |
| borrow, over the limit, reverts | **80,085** | 85,597 | 87,060 | 86,266 | -6.4% |
| liquidate, a healthy position, reverts | **70,523** | 72,531 | 73,243 | 72,751 | -2.8% |
| setAuthorizationWithSig, forged, reverts | **16,361** | 17,776 | 17,934 | 17,797 | -8.0% |

The runtime of Tarn has the 32 bytes of the domain separator, which the
constructor puts after the code. A byte of it costs 200 gas at creation under
Osaka and 1,530 under Glamsterdam.

| Bytes | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| runtime | 20,268 | 15,569 | **12,746** | 16,991 | +59.0% |
| creation | 20,431 | 16,001 | **13,149** | 17,394 | +55.4% |

What Morpho itself runs on four paths, without what its callees run. JUMPI
counts the guards and the branches.

| Opcode | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| supply, assets: SLOAD | **10** | 15 | 19 | 19 | -33.3% |
| supply, assets: SSTORE | **6** | **6** | **6** | **6** | +0.0% |
| supply, assets: KECCAK256 | **4** | 14 | 15 | 15 | -71.4% |
| supply, assets: JUMPI | **35** | 89 | 89 | 89 | -60.7% |
| borrow, assets: SLOAD | **12** | 21 | 27 | 27 | -42.9% |
| borrow, assets: SSTORE | **6** | **6** | **6** | **6** | +0.0% |
| borrow, assets: KECCAK256 | **4** | 22 | 25 | 25 | -81.8% |
| borrow, assets: JUMPI | **50** | 98 | 98 | 98 | -49.0% |
| accrueInterest: SLOAD | **6** | 10 | 12 | 12 | -40.0% |
| accrueInterest: SSTORE | **3** | **3** | **3** | **3** | +0.0% |
| accrueInterest: KECCAK256 | **2** | 9 | 9 | 9 | -77.8% |
| accrueInterest: JUMPI | **29** | 34 | 34 | 34 | -14.7% |
| accrueInterest, with a fee: SLOAD | **10** | 16 | 19 | 19 | -37.5% |
| accrueInterest, with a fee: SSTORE | **5** | **5** | **5** | **5** | +0.0% |
| accrueInterest, with a fee: KECCAK256 | **4** | 14 | 15 | 15 | -71.4% |
| accrueInterest, with a fee: JUMPI | **37** | 44 | 44 | 44 | -15.9% |

### How to read them

- Every path that writes is cheaper than all three builds of the original. The
  same words of storage are written. What is saved are warm reads, hashes of
  the same key and guards, as the table above counts them.
- The creation loses to all three, by 57% under Osaka and 58% under
  Glamsterdam against the smallest. Tarn's runtime is 7,522 bytes longer than
  that one. By calculation a `supply` earns the difference back after 300 calls
  under Osaka and 2,148 under Glamsterdam.
- `feeRecipient`, `market`, `idToMarketParams` and `DOMAIN_SEPARATOR` lose, by
  up to 75 gas. The entry compares eight selectors one after the other and
  searches for the others only then, so a short getter pays for the methods
  before it: 296 of the 354 gas of `DOMAIN_SEPARATOR` go before its body.
- `createMarket` gains 1% at most: it is storage, whatever compiles it.

### Where the gas goes

The gas that Morpho itself uses, without its callees, on Osaka. What is spent
up to the method is in the other columns as well, so a row adds up without
that one. The second row of a path is the cheapest build of the original.

| Path, Osaka | Code | Own gas | up to the method | SWAP, POP, DUP, PUSH | SLOAD, SSTORE | calls | hash, memory, log | jumps | computing |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| supply, assets | Tarn | 33,990 | 33 (0%) | 1,684 (5%) | 20,800 (61%) | 5,316 (16%) | 4,673 (14%) | 1,062 (3%) | 455 (1%) |
| supply, assets | solc 0.8.19, 999999 | 38,123 | 542 (1%) | 3,183 (8%) | 21,300 (56%) | 5,317 (14%) | 5,359 (14%) | 1,934 (5%) | 1,030 (3%) |
| borrow, assets | Tarn | 37,230 | 77 (0%) | 1,741 (5%) | 21,000 (56%) | 7,924 (21%) | 4,929 (13%) | 1,097 (3%) | 539 (1%) |
| borrow, assets | solc 0.8.19, 999999 | 43,937 | 278 (1%) | 4,238 (10%) | 21,900 (50%) | 7,919 (18%) | 6,091 (14%) | 2,466 (6%) | 1,323 (3%) |
| liquidate, collateral | Tarn | 44,723 | 165 (0%) | 4,163 (9%) | 21,000 (47%) | 10,632 (24%) | 6,260 (14%) | 1,872 (4%) | 796 (2%) |
| liquidate, collateral | solc 0.8.19, 999999 | 49,719 | 586 (1%) | 5,138 (10%) | 22,200 (45%) | 10,634 (21%) | 6,836 (14%) | 3,114 (6%) | 1,797 (4%) |
| DOMAIN_SEPARATOR | Tarn | 354 | 296 (84%) | 142 (40%) | 0 (0%) | 0 (0%) | 15 (4%) | 142 (40%) | 55 (16%) |
| DOMAIN_SEPARATOR | solc 0.8.34, 999999 | 279 | 210 (75%) | 108 (39%) | 0 (0%) | 0 (0%) | 24 (9%) | 102 (37%) | 45 (16%) |

## What is checked by running

- `make compare` sends 20,013 random calls to Tarn and to each of the three
  builds of the original, under both forks: 120,078 comparisons of the status,
  the returned bytes, the logs and the storage of Morpho and of all that it
  calls, and none differs. The callees are the mocks, among them tokens that
  refuse, answer nothing or have no code. Each run has the same calls, and the
  table below says how they end.
- `make suite` runs the original's own Foundry tests on the proved bytes: 138
  pass and none fails. One is left out, `testExtSloads`. The tests read storage
  through `extSloads`, and here a cheat code does that for them. The same 138
  pass on the bytes of solc.
- `make check` compares the storage layout with
  [storage.lock.json](storage.lock.json).

| Random calls | Return | Revert |
| --- | ---: | ---: |
| supply | 1,258 | 2,091 |
| withdraw | 545 | 786 |
| borrow | 1,121 | 1,510 |
| repay | 305 | 1,009 |
| supplyCollateral | 1,201 | 1,454 |
| withdrawCollateral | 184 | 464 |
| liquidate | 113 | 2,576 |
| of these, with bad debt | 35 | |
| flashLoan | 230 | 426 |
| setAuthorizationWithSig | 640 | 737 |
| setAuthorization | 210 | 436 |
| accrueInterest | 568 | 69 |
| createMarket | 8 | 717 |
| setFee | 161 | 151 |
| setFeeRecipient | 63 | 36 |
| setOwner | 50 | 35 |
| enableIrm | 7 | 75 |
| enableLltv | 73 | 10 |
| the ten views | 608 | 4 |
| no such method | 0 | 82 |
| all | 7,345 | 12,668 |

The first 13 calls set the markets up: the eight of `createMarket`, two of
`enableIrm` and three of `enableLltv`. So no random `createMarket` returned,
and beyond those eight only the tables above and the original's tests run one
that does.

## What is proved

`tarn build` proves these with axioms `[propext, Quot.sound]` alone:

- `Verified.bytecode`: the runtime computes `dispatch` of Main.lean, for every
  call, every state of the account and every answer of its callees.
- `Verified.encodedCall`: calldata as Solidity encodes it reaches the method
  with those arguments.
- `Created.bytecode`: the same of the constructor.

[Spec.lean](formal/Spec.lean) adds what the source means, with the same two
axioms:

| Theorem | Says |
| --- | --- |
| `solvent`, `kept` | After every call of Morpho, and after every call that a callee makes to it meanwhile, to any depth, `totalBorrowAssets <= totalSupplyAssets` of a market, if that held before |
| `nonce_rises`, `owner_stays` | Through the same calls the nonce of an account never falls, and the owner stays the owner unless the owner calls |
| `fresh`, `created` | Storage that is empty but for the owner has the invariant, and the constructor leaves such storage in a new account |
| `premises_hold` | There is a hash with which every call meets the premises on slots. It is a toy, with which all markets lie at one slot and all positions at another, so this shows that the premises do not contradict each other and nothing of Keccak-256 |
| `borrow_premises` | One state in which all premises of `borrow_goes` hold together, with the same toy hash: 100 tokens supplied, 50 borrowed, and a loan of one more goes through |
| `owner_only` | `setOwner`, `setFeeRecipient`, `enableIrm`, `enableLltv` and `setFee` revert with "not owner" for everybody else |
| `strangers` | `withdraw`, `borrow` and `withdrawCollateral` never return for a caller that the account has not authorized |
| `signature_result` | `setAuthorizationWithSig` returns only in time, with the account's nonce and a signature from which ecrecover takes the account. The nonce is then one higher and the flag as signed |
| `borrow_healthy`, `withdrawCollateral_healthy` | If they return, the account owes nothing or no more than its collateral allows at the oracle's price |
| `healthy_stays` | `liquidate` never returns on a healthy account in a block where interest was accrued already |
| `supply_goes`, `withdraw_goes`, `borrow_goes`, `repay_goes`, `createMarket_goes`, `setOwner_goes`, `setOwner_returns` | Under conditions that each names, the call returns, with exactly these totals and shares after it |
| `runtime_kept`, `runtime_withdraw`, `runtime_borrow`, `runtime_createMarket`, `runtime_setOwner` | The same of the deployed bytes |

What this does not cover:

- `solvent`, `kept`, `nonce_rises` and `owner_stays` assume `Reentered`: all
  that a callee can do to Morpho's storage is to call Morpho, with calls that
  are `Clean`. That nobody else writes this storage is not proved here. The
  [EthLib bridge](../../bridges/ethlib) proves it for other projects and
  refuses this build: its scan cannot tell the STATICCALLs of the shared parts
  from closed ones.
- That the slots at hand are distinct is a hypothesis: `Apart`, and `Clean`,
  which is also asked of each call that comes back in. The hash is a parameter
  of the model and no theorem speaks of Keccak-256 itself.
- The invariant is about the totals that Morpho writes down. That Morpho holds
  the tokens, or that the shares of all accounts add up, is not proved.
- `borrow_healthy`, `withdrawCollateral_healthy`, `healthy_stays` and the
  `_goes` theorems of the methods on a market take callees that leave Morpho's
  storage as it is. `healthy_stays`, `supply_goes`, `withdraw_goes`,
  `borrow_goes` and `repay_goes` also start in the block of the last accrual.
- The `_goes` theorems of `supply`, `withdraw`, `borrow` and `repay` are for an
  amount of assets, and for no callback. `createMarket_goes` is for a market
  without a rate model. `liquidate` has none.
- Gas, the memory limit and the depth of the stack are outside the model.
- That the contract equals the original is tested, as above, and not proved.

## Time and memory

One process at a time, with `LEAN_NUM_THREADS=1`, on an Apple Silicon Mac. The
memory is the peak of the largest single process. `tarn build` does the first
two in one run. They were measured as two commands, before it took in the second.

| Stage | Time | Peak memory | Where the peak is |
| --- | ---: | ---: | --- |
| `tarn build --no-verify` | 396 s | 2,611 MB | reading Main.lean |
| `tarn build --proof-only` | 990 s | 3,199 MB | `Statements.lean`, the kernel's check of the runtime |
| `lake build +Spec` | 18 s | 2,301 MB | `Spec.lean` |
| `tarn audit` | 975 s | 3,267 MB | `leanchecker --fresh Statements` |

Most of a replay is there for a small project too: 2,338 MB for the 1,260
bytes of [erc20](../erc20) and 2,187 MB for the 3,211 of
[pool](../../tests/pool). A fresh replay checks the library and Lean's own
modules as well, whatever the project. Morpho adds about 1 GB to that, and no
single theorem does. Of those that take 300 ms or more, 154 check a stretch of
the code, 21 a group of its branches and 48 a list of facts, and none raises
the peak by more than 0.5 GB.

## Reproduce

From the root run `make build lean` once, then here:

```sh
make check      # Build, theorems, Spec.lean and the storage layout
make compare    # The tables, compared with this page. Fetches the original once
make suite      # The original's Foundry tests on the proved bytes
make audit      # And `tarn audit`: 87 pins and a fresh replay of the proofs
```

`make compare` needs solc 0.8.19 and 0.8.34 where svm puts them. The figures
come from revm in [morpho_bench.rs](../../evmrun/examples/morpho_bench.rs).

## License and attribution

This directory is under GPL-2.0-or-later, as the original is, except for
[Mocks.sol](reference/Mocks.sol), which is ours and under MIT. No source or
test of the original is in this repository. `make fetch` downloads them at
`019087435a57416792e0d6f074f65ca01c394a90`, compares each file with
[upstream.sha256](reference/upstream.sha256) and checks that the code is that of
`v1.0.0` but for comments, pragma lines and white space.
