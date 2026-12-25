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
more than it was supplied with, its shares are those of its accounts, and
nobody takes from an account that has not authorized them. The contracts that it
calls may answer anything and may call Morpho again, to any depth. That this is
the only way in which they change Morpho's storage is
[an assumption](#what-is-proved), and so is that the hashes at hand do not
collide.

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

Tarn is built with `opt = "size"`. Its default, `opt = "gas"`, gives 17,333
bytes for less gas and has [a table of its own](#the-build-for-gas).

| Osaka | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation transaction | **2,673,329** | 3,434,706 | 2,838,328 | 3,739,896 | -5.8% |
| supply, assets | **72,611** | 77,531 | 78,811 | 78,135 | -6.3% |
| supply, assets, with a fee | **97,497** | 103,418 | 104,970 | 104,174 | -5.7% |
| supply, assets, same block | **34,214** | 37,378 | 38,238 | 37,845 | -8.5% |
| supply, shares | **72,717** | 77,690 | 78,966 | 78,288 | -6.4% |
| supply, with a callback | **77,359** | 82,400 | 83,733 | 83,042 | -6.1% |
| withdraw, assets | **72,900** | 78,271 | 79,734 | 78,999 | -6.9% |
| withdraw, assets, same block | **36,503** | 40,117 | 41,160 | 40,708 | -9.0% |
| withdraw, shares, for another | **75,110** | 80,403 | 81,872 | 81,127 | -6.6% |
| borrow, assets | **80,651** | 87,688 | 89,507 | 88,599 | -8.0% |
| borrow, assets, same block | **44,254** | 49,534 | 50,933 | 50,308 | -10.7% |
| borrow, shares, for another | **82,861** | 89,805 | 91,645 | 90,727 | -7.7% |
| repay, assets | **72,870** | 77,494 | 78,687 | 77,953 | -6.0% |
| repay, shares, all | **72,976** | 77,653 | 78,848 | 78,112 | -6.0% |
| repay, with a callback | **77,618** | 82,386 | 83,612 | 82,871 | -5.8% |
| supplyCollateral | **28,229** | 30,126 | 30,551 | 30,251 | -6.3% |
| supplyCollateral, first | **45,329** | 47,226 | 47,651 | 47,351 | -4.0% |
| withdrawCollateral | **79,538** | 85,184 | 86,248 | 85,522 | -6.6% |
| withdrawCollateral, no debt | **71,926** | 76,599 | 77,447 | 76,804 | -6.1% |
| liquidate, collateral | **100,129** | 108,329 | 110,126 | 109,130 | -7.6% |
| liquidate, shares | **100,072** | 108,037 | 109,887 | 108,895 | -7.4% |
| liquidate, with bad debt | **101,322** | 111,436 | 114,061 | 112,793 | -9.1% |
| flashLoan | **28,382** | 30,961 | 31,344 | 31,137 | -8.3% |
| accrueInterest | **46,215** | 48,258 | 48,720 | 48,350 | -4.2% |
| accrueInterest, with a fee | **71,101** | 74,138 | 74,872 | 74,382 | -4.1% |
| accrueInterest, same block | **3,018** | 3,283 | 3,325 | 3,238 | -6.8% |
| createMarket | **172,109** | 173,668 | 174,147 | 173,799 | -0.9% |
| createMarket, no rate model | **120,445** | 121,629 | 121,975 | 121,714 | -1.0% |
| setAuthorization | **24,805** | 25,690 | 25,784 | 25,711 | -3.4% |
| setAuthorizationWithSig | **35,286** | 36,634 | 36,954 | 36,753 | -3.7% |
| setFee | **50,052** | 52,902 | 53,464 | 53,028 | -5.4% |
| setFeeRecipient | **8,705** | 9,412 | 9,527 | 9,440 | -7.5% |
| setOwner | **6,589** | 6,750 | 6,839 | 6,776 | -2.4% |
| enableIrm | **25,837** | 26,396 | 26,490 | 26,427 | -2.1% |
| enableLltv | **25,704** | 26,347 | 26,444 | 26,399 | -2.4% |
| owner | **2,475** | 2,676 | 2,692 | 2,674 | -7.4% |
| feeRecipient | 2,437 | 2,412 | 2,431 | **2,410** | +1.1% |
| position | **4,738** | 5,045 | 5,080 | 5,041 | -6.0% |
| market | **6,915** | 6,929 | 6,966 | 6,927 | -0.2% |
| idToMarketParams | 11,090 | 10,963 | 11,009 | **10,958** | +1.2% |
| isIrmEnabled | **2,607** | 2,980 | 3,011 | 2,978 | -12.5% |
| isLltvEnabled | **2,555** | 2,814 | 2,815 | 2,812 | -9.1% |
| isAuthorized | **2,666** | 2,810 | 2,857 | 2,806 | -5.0% |
| nonce | **2,564** | 2,687 | 2,715 | 2,685 | -4.5% |
| DOMAIN_SEPARATOR | 354 | 281 | 282 | **279** | +26.9% |
| supply, no such market, reverts | **2,890** | 3,913 | 4,054 | 3,964 | -26.1% |
| withdraw, by a stranger, reverts | **5,162** | 6,443 | 6,727 | 6,559 | -19.9% |
| withdraw, more than is there, reverts | **48,789** | 52,209 | 53,121 | 52,650 | -6.6% |
| borrow, over the limit, reverts | **60,120** | 65,997 | 67,460 | 66,666 | -8.9% |
| liquidate, a healthy position, reverts | **56,637** | 60,131 | 60,843 | 60,351 | -5.8% |
| setAuthorizationWithSig, forged, reverts | **26,319** | 27,676 | 27,834 | 27,697 | -4.9% |
| setOwner, by a stranger, reverts | **2,605** | 2,738 | 2,699 | 2,660 | -2.1% |

Under Glamsterdam the reverts before a write and the views cost what they do
under Osaka, and its table leaves them out.

| Glamsterdam | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation transaction | **18,884,755** | 24,387,018 | 20,035,522 | 26,583,732 | -5.7% |
| supply, assets | **204,631** | 209,551 | 210,831 | 210,155 | -2.3% |
| supply, assets, with a fee | **317,537** | 323,458 | 325,010 | 324,214 | -1.8% |
| supply, assets, same block | **63,514** | 66,678 | 67,538 | 67,145 | -4.7% |
| supply, shares | **204,737** | 209,710 | 210,986 | 210,308 | -2.4% |
| supply, with a callback | **209,879** | 214,920 | 216,253 | 215,562 | -2.3% |
| withdraw, assets | **204,920** | 210,291 | 211,754 | 211,019 | -2.6% |
| withdraw, assets, same block | **65,803** | 69,417 | 70,460 | 70,008 | -5.2% |
| withdraw, shares, for another | **207,130** | 212,423 | 213,892 | 213,147 | -2.5% |
| borrow, assets | **213,071** | 220,108 | 221,927 | 221,019 | -3.2% |
| borrow, assets, same block | **73,954** | 79,234 | 80,633 | 80,008 | -6.7% |
| borrow, shares, for another | **215,281** | 222,225 | 224,065 | 223,147 | -3.1% |
| repay, assets | **204,890** | 209,514 | 210,707 | 209,973 | -2.2% |
| repay, shares, all | **204,996** | 209,673 | 210,868 | 210,132 | -2.2% |
| repay, with a callback | **210,138** | 214,906 | 216,132 | 215,391 | -2.2% |
| supplyCollateral | **50,329** | 52,226 | 52,651 | 52,351 | -3.6% |
| supplyCollateral, first | **148,249** | 150,146 | 150,571 | 150,271 | -1.3% |
| withdrawCollateral | **211,958** | 217,604 | 218,668 | 217,942 | -2.6% |
| withdrawCollateral, no debt | **203,946** | 208,619 | 209,467 | 208,824 | -2.2% |
| liquidate, collateral | **247,449** | 255,649 | 257,446 | 256,450 | -3.2% |
| liquidate, shares | **247,392** | 255,357 | 257,207 | 256,215 | -3.1% |
| liquidate, with bad debt | **248,642** | 258,756 | 261,381 | 260,113 | -3.9% |
| flashLoan | **43,882** | 46,461 | 46,844 | 46,637 | -5.6% |
| accrueInterest | **156,135** | 158,178 | 158,640 | 158,270 | -1.3% |
| accrueInterest, with a fee | **269,041** | 272,078 | 272,812 | 272,322 | -1.1% |
| createMarket | **788,049** | 790,008 | 790,487 | 790,139 | -0.2% |
| createMarket, no rate model | **560,045** | 561,629 | 561,975 | 561,714 | -0.3% |
| setAuthorization | **112,825** | 113,710 | 113,804 | 113,731 | -0.8% |
| setAuthorizationWithSig | **130,406** | 131,854 | 132,174 | 131,973 | -1.1% |
| setFee | **159,972** | 162,822 | 163,384 | 162,948 | -1.8% |
| setFeeRecipient | **15,905** | 16,612 | 16,727 | 16,640 | -4.3% |
| setOwner | **13,789** | 13,950 | 14,039 | 13,976 | -1.2% |
| enableIrm | **113,857** | 114,416 | 114,510 | 114,447 | -0.5% |
| enableLltv | **113,724** | 114,367 | 114,464 | 114,419 | -0.6% |
| withdraw, more than is there, reverts | **60,789** | 64,209 | 65,121 | 64,650 | -5.3% |
| borrow, over the limit, reverts | **79,720** | 85,597 | 87,060 | 86,266 | -6.9% |
| liquidate, a healthy position, reverts | **69,037** | 72,531 | 73,243 | 72,751 | -4.8% |
| setAuthorizationWithSig, forged, reverts | **16,419** | 17,776 | 17,934 | 17,797 | -7.6% |

The runtime of Tarn has the 32 bytes of the domain separator, which the
constructor puts after the code. A byte of it costs 200 gas at creation under
Osaka and 1,530 under Glamsterdam.

| Bytes | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| runtime | **12,005** | 15,569 | 12,746 | 16,991 | -5.8% |
| creation | **12,168** | 16,001 | 13,149 | 17,394 | -7.5% |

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
| accrueInterest: SLOAD | **7** | 10 | 12 | 12 | -30.0% |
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
- The creation is cheaper than all three, by 6% against the smallest of them,
  whose runtime is 741 bytes longer. The accrual of interest, which eight places
  of the source share, is there once: a
  [region](../../formal/Tarn/Tx/DESIGN.md#regions-in-a-project) of 966 bytes
  before other code is shared, that the build finds by itself.
- `feeRecipient`, `idToMarketParams` and `DOMAIN_SEPARATOR` lose, by up to 132
  gas. The entry compares eight selectors one after the other and
  searches for the others only then, so a short getter pays for the methods
  before it: 296 of the 354 gas of `DOMAIN_SEPARATOR` go before its body.
- `createMarket` gains 1% at most: it is storage, whatever compiles it.

### Where the gas goes

The gas that Morpho itself uses, without its callees, on Osaka. What is spent
up to the method is in the other columns as well, so a row adds up without
that one. The second row of a path is the cheapest build of the original.

| Path, Osaka | Code | Own gas | up to the method | SWAP, POP, DUP, PUSH | SLOAD, SSTORE | calls | hash, memory, log | jumps | computing |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| supply, assets | Tarn | 33,203 | 33 (0%) | 1,295 (4%) | 20,800 (63%) | 5,316 (16%) | 4,607 (14%) | 559 (2%) | 626 (2%) |
| supply, assets | solc 0.8.19, 999999 | 38,123 | 542 (1%) | 3,183 (8%) | 21,300 (56%) | 5,317 (14%) | 5,359 (14%) | 1,934 (5%) | 1,030 (3%) |
| borrow, assets | Tarn | 36,900 | 77 (0%) | 1,568 (4%) | 21,000 (57%) | 7,924 (21%) | 4,869 (13%) | 754 (2%) | 785 (2%) |
| borrow, assets | solc 0.8.19, 999999 | 43,937 | 278 (1%) | 4,238 (10%) | 21,900 (50%) | 7,919 (18%) | 6,091 (14%) | 2,466 (6%) | 1,323 (3%) |
| liquidate, collateral | Tarn | 41,519 | 165 (0%) | 2,297 (6%) | 21,000 (51%) | 10,632 (26%) | 5,462 (13%) | 1,116 (3%) | 1,012 (2%) |
| liquidate, collateral | solc 0.8.19, 999999 | 49,719 | 586 (1%) | 5,138 (10%) | 22,200 (45%) | 10,634 (21%) | 6,836 (14%) | 3,114 (6%) | 1,797 (4%) |
| DOMAIN_SEPARATOR | Tarn | 354 | 296 (84%) | 142 (40%) | 0 (0%) | 0 (0%) | 15 (4%) | 142 (40%) | 55 (16%) |
| DOMAIN_SEPARATOR | solc 0.8.34, 999999 | 279 | 210 (75%) | 108 (39%) | 0 (0%) | 0 (0%) | 24 (9%) | 102 (37%) | 45 (16%) |

### What the region costs

Measured under Osaka beside the build for size without the region, which has
18,724 bytes and not 11,973. Of the 51 calls above, 36 got cheaper, by up to
3,531 gas, and four cost the same. These got dearer:

| Path | More | From |
| --- | ---: | --- |
| accrueInterest, same block | 131 | 86 from the region and 45 from code shared before it, as below |
| setAuthorizationWithSig | 68 | The check of its arguments is now shared with other methods: 74 up to the first read of the time, with two more calls of shared code, and 6 less after it |
| the same, forged, reverts | 69 | As above, and 5 less after it |
| idToMarketParams, isLltvEnabled | 27 | The last test of the selector and the check of the calldata are now one stretch for both: two PUSH2, two JUMP, two JUMPDEST and a SWAP |
| nonce, isIrmEnabled, setOwner, by a stranger too, enableIrm, setFeeRecipient | 3 | One more stack operation around shared code |

`accrueInterest` in the block of the last accrual has nothing to do, and still
enters the region:

| Stretch | Without | With | What it is |
| --- | ---: | ---: | --- |
| up to the SLOAD of the last accrual | 579 | 624 | The arguments are checked in two shared stretches and not in place |
| up to the TIMESTAMP | 55 | 86 | The region is entered, and computes three masks and 10^18, which only the way with interest uses: 37 gas |
| up to the STOP | 49 | 104 | The words of the region are dropped, 9 POPs, and two JUMPs go back |

And `accrueInterest` reads storage 7 times and not 6. `lastUpdate` shares its
slot with `fee`, so to write one the other is read. Without the region the write
is there once for each side of `if marketParams.irm ≠ 0`, and the side that has
just read `fee` still has the word. In the region the write is there once, after
the sides meet. The side without a rate model has no such word, so the slot is
read again, for 100 gas. The way is cheaper by 268 gas all the same.

### The build for gas

`tarn build --opt gas` makes 30,963 bytes before anything is shared, and may have
24,544 beside the immutable word. Sharing alone gets it to 24,536. With the
region it has 17,333, so the build takes that one, and `tarn build --proof-only`
proves it. Gas under Osaka, the others beside the 30,963 bytes that no chain
takes:

| Path | 30,963 B | Shared, 24,536 B | With the region, 17,333 B | Size, 11,973 B |
| --- | ---: | ---: | ---: | ---: |
| supply, assets | 72,248 | +579 | -80 | +363 |
| supply, assets, same block | 33,803 | +321 | -32 | +411 |
| withdraw, assets | 72,466 | +558 | -14 | +434 |
| borrow, assets | 80,067 | +405 | -27 | +584 |
| repay, assets | 72,416 | +693 | -65 | +454 |
| withdrawCollateral | 78,951 | +489 | +29 | +587 |
| liquidate, collateral | 101,477 | +681 | -2,064 | -1,348 |
| liquidate, with bad debt | 102,801 | +681 | -2,360 | -1,479 |
| flashLoan | 28,130 | +93 | +0 | +252 |
| accrueInterest | 45,894 | +345 | +147 | +321 |
| accrueInterest, same block | 2,781 | +153 | +63 | +237 |
| createMarket | 171,908 | +180 | +4 | +201 |
| setAuthorizationWithSig | 35,204 | +60 | -4 | +82 |
| setFee | 49,465 | +414 | +384 | +587 |
| isLltvEnabled | 2,510 | +0 | +0 | +45 |
| withdraw, by a stranger, reverts | 4,981 | +315 | +78 | +181 |

With the region 37 of the 51 calls cost no more than without anything shared,
and none but these two over 78 gas more. `accrueInterest` pays 100 for the read
above. `setFee` pays that and 200 more: it writes `fee` into the slot of
`lastUpdate`, which was one write with that of the accrual and is now a read
and a write of its own. `liquidate` gains since fewer of its words go through
memory: 46 MSTORE and 11 MLOAD in place of 180 and 142.

The tests and the random calls [below](#what-is-checked-by-running) passed on
this build too. Its creation costs 3,832,520 gas under Osaka, and 27,173,748
under Glamsterdam.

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
| `sumSupplySharesCorrect`, `sumBorrowSharesCorrect` | Through the same calls each total of shares of a market is the sum of what the accounts on a list have |
| `borrowLessThanSupply` | Through the same calls `totalBorrowAssets <= totalSupplyAssets` of a market. `solvent` says so too, and asks more of the slots of accounts |
| `feeInRange`, `lltvSmallerThanWad` | Through the same calls the fee of a market is at most 25%, and a limit that is enabled is below 100%: `L >= WAD` never is |
| `userCannotLoseSupplyShares`, `userCannotGainBorrowShares`, `userCannotLoseCollateral`, `userWithoutBorrowCannotLoseCollateral` | Calls of others, whom an account has not authorized, take no supply shares from it, make it owe no more shares, and take no collateral unless they liquidate it, which they cannot while it owes nothing |
| `authorizationStays` | Whom an account authorizes changes only by its own call or by its signature |
| `books_fresh`, `books_created`, `lltv_created` | Both sums, the fee and the totals hold in storage that is empty but for the owner, and after the constructor, which enables no limit |
| `sites_hold`, `lltv_premises` | With a toy hash and the accounts 0 and 1, the premises of these rules hold together, those of `lltvSmallerThanWad` for each `L >= WAD` |
| `premises_hold` | There is a hash with which every call meets the premises on slots. It is a toy, with which all markets lie at one slot and all positions at another, so this shows that the premises do not contradict each other and nothing of Keccak-256 |
| `borrow_premises` | One state in which all premises of `borrow_goes` hold together, with the same toy hash: 100 tokens supplied, 50 borrowed, and a loan of one more goes through |
| `owner_only` | `setOwner`, `setFeeRecipient`, `enableIrm`, `enableLltv` and `setFee` revert with "not owner" for everybody else |
| `strangers` | `withdraw`, `borrow` and `withdrawCollateral` never return for a caller that the account has not authorized |
| `signature_result` | `setAuthorizationWithSig` returns only in time, with the account's nonce and a signature from which ecrecover takes the account. The nonce is then one higher and the flag as signed |
| `borrow_healthy`, `withdrawCollateral_healthy` | If they return, the account owes nothing or no more than its collateral allows at the oracle's price |
| `healthy_stays` | `liquidate` never returns on a healthy account in a block where interest was accrued already |
| `supply_goes`, `withdraw_goes`, `borrow_goes`, `repay_goes`, `createMarket_goes`, `setOwner_goes`, `setOwner_returns` | Under conditions that each names, the call returns, with exactly these totals and shares after it |
| `withdrawCollateral_goes`, `canWithdrawCollateralAll` | An account that owes nothing takes back any part of its collateral, or all of it, and the oracle is not asked |
| The theorems named `_refuses` | Which check of each of the 17 methods that are not views refuses a call, in their order, with its exact message: "market not created", "inconsistent input", "zero assets", "zero address", "unauthorized", "already set", "max fee exceeded", "max LLTV exceeded", "IRM not enabled", "LLTV not enabled", "market already created", "signature expired", "invalid nonce" and "invalid signature" |
| `runtime_claim` | Any claim about `dispatch` is one about the deployed bytes |
| `runtime_kept`, `runtime_books`, `runtime_borrowLessThanSupply`, `runtime_lltvSmallerThanWad` | The invariants above of the deployed bytes |
| `runtime_withdraw`, `runtime_borrow`, `runtime_createMarket`, `runtime_setOwner`, `runtime_canWithdrawCollateralAll` | What goes through, of the deployed bytes and from calldata on |
| `runtime_withdraw_refuses`, `runtime_borrow_refuses`, `runtime_withdrawCollateral_refuses`, `runtime_createMarket_refuses`, `runtime_setFee_refuses`, `runtime_enableLltv_refuses`, `runtime_setAuthorizationWithSig_refuses` | The deployed bytes revert with exactly that message, from calldata on. For `setFee` and `enableLltv` "not owner" is among them |

### Beside the rules of Certora

The original has rules for the Certora Prover in
[certora/specs](https://github.com/morpho-org/morpho-blue/tree/019087435a57416792e0d6f074f65ca01c394a90/certora/specs),
read here at `019087435a57416792e0d6f074f65ca01c394a90`, the commit that
`make fetch` takes the original from. Of the 103 rules and invariants in the 16
files there, 30 have a theorem here that corresponds, 7 have a part of one and
66 have none. The names of our theorems follow theirs where the claims
correspond. They are proved of another subject: the Prover checks the Solidity
source of the original and some harnesses, and these theorems are about
Main.lean and through `Verified.bytecode` about our bytes. Neither result
carries over to the other contract.

These differences hold for every row of the first table:

- Ours hold through every call that a callee makes back, to any depth, under
  `Reentered`. Each of those calls has to be `Meets` too, and `Stranger` for the
  rules about an account.
- That slots differ is a premise here (`Site.Apart`, `Meets`, for one market and
  a finite list of accounts). Their specs have no such premise.
- Theirs quantify over all markets and accounts at once. Ours take any one
  market, and accounts that are on the list.

| Certora, file and rule | Here | What differs |
| --- | --- | --- |
| ConsistentState `borrowLessThanSupply` | `borrowLessThanSupply`, `runtime_borrowLessThanSupply` | Nothing more |
| ConsistentState `feeInRange` | `feeInRange` | Nothing more. ExchangeRate has the rule again |
| ConsistentState `lltvSmallerThanWad` | `lltvSmallerThanWad`, `runtime_lltvSmallerThanWad` | One limit `L` at a time. If `L >= WAD` its slot is on the list `extra` of the `Site` |
| ConsistentState `sumSupplySharesCorrect`, `sumBorrowSharesCorrect` | The same names, `runtime_books` | Their sum is over all addresses, ours over the list, which has to hold everyone whom a call names on the market |
| ConsistentState `onlyUserCanAuthorizeWithoutSig` | `authorizationStays` | Theirs leaves `setAuthorizationWithSig` out. Ours has it for calls without a valid signature of the account |
| ConsistentState `userCannotLoseSupplyShares`, `userCannotGainBorrowShares` | The same names | Nothing more |
| ConsistentState `userCannotLoseCollateralExceptLiquidate` | `userCannotLoseCollateral` | Theirs leaves `liquidate` out. Ours has it where it names another account |
| ConsistentState `userWithoutBorrowCannotLoseCollateral` | The same name | Ours adds that the account still owes nothing |
| ConsistentState `nonceCannotDecrease` | `nonce_rises` | Ours is weaker: the nonce never falls. Theirs is that one call raises it by one at most. The premises are `Clean`, not `Meets` |

These are claims about one call of one method. They need no `Site`:

| Certora, file and rule | Here | What differs |
| --- | --- | --- |
| Reverts `setOwnerRevertCondition` | `owner_only`, `owner_refuses`, `setOwner_returns` | Theirs is one equivalence. Ours are its two directions, in a frame that may write. That ether is refused is not stated |
| Reverts `enableIrmRevertCondition`, `enableLltvRevertCondition`, `setFeeRecipientRevertCondition` | `owner_only`, `owner_refuses`, `runtime_enableLltv_refuses` | Ours say when it reverts and with which message, not that it returns otherwise. Nothing about ether |
| Reverts `setFeeInputValidation`, `createMarketInputValidation` | `owner_only`, `setFee_refuses`, `createMarket_refuses` and their `runtime_` forms | Ours have the message. Nothing about ether |
| Reverts `withdrawInputValidation`, `borrowInputValidation`, `withdrawCollateralInputValidation` | `withdraw_refuses`, `borrow_refuses`, `withdrawCollateral_refuses` and their `runtime_` forms | Theirs has `onBehalf = 0` as a case, under the invariant that 0 authorizes nobody. Ours has every account that did not authorize the caller |
| Reverts `supplyInputValidation`, `repayInputValidation`, `supplyCollateralInputValidation`, `flashLoanInputValidation`, `liquidateInputValidation`, `accrueInterestInputValidation` | The theorem of the method named `_refuses` | Ours have the message, and are of the source with its arguments decoded |
| Reverts `setAuthorizationWithSigInputValidation` | `setAuthorizationWithSig_refuses`, `runtime_setAuthorizationWithSig_refuses` | Ours adds the signature. It leaves out the last nonce of all, 2^256 - 1, which ends in a panic |
| Reachability `setAuthorizationWithSigChangesNonceAndAuthorizes` | `signature_result` | Ours adds the deadline, the nonce and the signature. That two slots differ is a premise |
| Liveness `canWithdrawCollateralAll` | `canWithdrawCollateralAll`, `runtime_canWithdrawCollateralAll` | Ours is only for the block of the last accrual, and assumes that the token pays (`Pays`) where theirs has its balance. Ours is also for a caller whom the account authorized |

And these have a part of theirs:

| Certora, file and rule | Here | What is missing |
| --- | --- | --- |
| Health `healthyUserCannotLoseCollateral` | `healthy_stays`, `userCannotLoseCollateral` | They are two claims and not one: `liquidate` never returns on a healthy account, and nothing else takes collateral from it. The first is for callees that leave the storage of Morpho as it is |
| StayHealthy `stayHealthy` | `borrow_healthy`, `withdrawCollateral_healthy` | Only these two methods, and only the account that they act for, which need not have been healthy before |
| Reachability `supplyChangesTokensAndShares`, `withdrawChangesTokensAndShares`, `borrowChangesTokensAndShares`, `repayChangesTokensAndShares`, `withdrawCollateralChangesTokensAndBalance` | `supply_goes`, `withdraw_goes`, `borrow_goes`, `repay_goes`, `withdrawCollateral_goes` | The balances of the tokens, an amount given in shares, and the callback. Ours say under which conditions the call returns, which theirs do not |

No theorem here corresponds to the other 66, listed here, nor to the rules under
`periphery/`, which are about other contracts:

- ConsistentState: `hashOfMarketParamsOf`, `marketParamsOfHashOf`,
  `idleAmountLessThanBalance`, `onlyEnabledLltv`, `onlyEnabledIrm`, `libIdUnique`,
  `noTimeTravel`, `lastUpdateNonZero`, `lastUpdateCannotDecrease`,
  `irmCannotBeDisabled`, `lltvCannotBeDisabled` and
  `idToMarketParamsForCreatedMarketCannotChange`.
- Reverts: `notCreatedIsEmpty` and `zeroDoesNotAuthorize`.
- Liveness: `canRepayAll` and `canWithdrawAll`.
- Health: `alwaysCollateralized` and
  `liquidateEquivalentInputDebtAndInputCollateral`.
- StayHealthy: the three rules about `liquidate`.
- Reachability: `supplyCollateralChangesTokensAndBalance`,
  `liquidateChangesTokens` and the five named `ByPassingShares`.
- All of AccrueInterest, AccrueInterestFirst, AccrueInterestWrites,
  AssetsAccounting, ExactMath, ExchangeRate but for `feeInRange`, LibSummary,
  LiquidateBuffer, Reentrancy and Transfer.

### In Ethereum's EthLib

`solid_upheld` puts four of the rules into one invariant of a market, `Solid`:
each total is the sum of the shares, the market owes no more than it was
supplied with, the fee is at most 25%, and no watched flag is set, such as that
of a limit of 100% or more. The audit takes it to frames of
[EthLib](https://github.com/ethereum/EthLib), Ethereum's executable
specification:

```sh
tarn audit --ethlib --invariant Spec.MorphoSpec.solid_upheld
```

`invariant_message` then says of a message, whoever sends it: if the market was
`Solid` before, it is after, provided that every message to Morpho inside of it,
at any depth and itself included, meets the premises below. So calls that come
back into Morpho from the token, the oracle, the rate model or a callback are
covered if they meet them, and only then. What this adds to the theorems about
the source is that `Reentered` is not assumed: that a callee can change this
storage only by calling Morpho is proved.
[These types](../../bridges/ethlib/audit/MorphoInvariant.lean)
state the theorem in full. Its premises:

- `Apart`: the watched slots are distinct, and the owner is in none of them.
  They are those of the market, of the accounts on a finite list, of the fee
  recipient and of the watched flags.
- `Meets`, of every message to Morpho inside: its calldata names an account on
  the list if it is about the watched market, a new fee recipient is on the list,
  and no other slot that it can write is a watched one. The slots are those of
  EthLib's Keccak-256. If one message that comes back in names an account off the
  list in the watched market, the theorem says nothing of the whole run.
- `Carries`: each message to Morpho runs the deployed code with its immutable
  word. This is a premise and is not proved.
- Each frame of Morpho finds ecrecover at address 1, and no message creates a
  contract at Morpho's address.
- At Glamsterdam, that Morpho is not at the system address.

The audit proves this at both forks for the runtime of 12,005 bytes with the
region. Its table has 719 labels at 458 places.

What it does not say:

- That `Meets` holds of real calls. `sites_hold` shows that the premises hold
  together under a toy hash. It has not been evaluated on Keccak-256.
- That a new Morpho is `Solid` in EthLib. `solid_fresh` and `books_created` are
  about the source, and no theorem takes the constructor to EthLib.
- Anything of the transaction around the message, of the ether that Morpho has,
  or of how much gas is enough.
- Anything of a frame of Morpho that fails. `invariant_frame`, the same claim for
  a frame of Morpho itself, is about one that succeeds.

### What this does not cover

- `solvent`, `kept`, `nonce_rises`, `owner_stays` and the rules about totals,
  sums, the fee, limits and accounts assume `Reentered`: all that a callee can
  do to Morpho's storage is to call Morpho, with calls that are `Clean` or
  `Meets`.
  For the totals, the sums, the fee and the limits `solid_upheld` needs no such
  assumption in EthLib, under [the premises above](#in-ethereums-ethlib). The
  others have no such theorem yet.
- That the slots at hand are distinct is a hypothesis: `Apart`, and `Clean` or
  `Meets`, which is also asked of each call that comes back in. The hash is a
  parameter of the model and no theorem speaks of Keccak-256 itself.
- The invariants are about the totals that Morpho writes down. That Morpho holds
  the tokens is not proved.
- The sums are over a finite list of accounts. It has to hold each account that
  a call names on the market, each fee recipient that a call sets, and the
  first recipient, which is the account 0. A call that names somebody else is
  outside these theorems.
- The rules about an account are for calls of others alone, none of whom it has
  authorized, and for calls that carry no signature of it. A share that is not
  taken may still lose its worth, where bad debt is written off.
- Each part of a `_refuses` theorem is about one failing check. They do not say
  that nothing else reverts. Seven of them have a `runtime_` form. Those of
  `supply`, `repay`, `supplyCollateral`, `liquidate` and `flashLoan`, which take
  `bytes`, and of `accrueInterest`, `setAuthorization`, `setOwner`,
  `setFeeRecipient` and `enableIrm` are about the method with its arguments
  decoded. No theorem says which calldata the decoder refuses, or that a call
  with ether is.
- `borrow_healthy`, `withdrawCollateral_healthy`, `healthy_stays` and the
  `_goes` theorems of the methods on a market take callees that leave Morpho's
  storage as it is. `Pays`, in all of the `_goes` theorems that move a token,
  is for tokens that answer with 32 bytes of the word 1: one that returns
  nothing is outside it. `healthy_stays`, `supply_goes`, `withdraw_goes`,
  `borrow_goes`, `repay_goes` and `withdrawCollateral_goes` also start in the
  block of the last accrual.
- The `_goes` theorems of `supply`, `withdraw`, `borrow` and `repay` are for an
  amount of assets, and for no callback. `createMarket_goes` is for a market
  without a rate model. `liquidate` has none.
- Gas, the memory limit and the depth of the stack are outside the model.
- That the contract equals the original is tested, as above, and not proved.

## Time and memory

One process at a time, with `LEAN_NUM_THREADS=1`, on an Apple Silicon Mac that
ran other work beside it. No other Lean ran when the two Spec stages started.
The memory is the peak of all processes of a stage together.

| Stage | Time | Peak memory | Where the peak is |
| --- | ---: | ---: | --- |
| `tarn build --no-verify` | 503 s | 2,726 MB | The search over the code, with the reader's Lean process still there |
| `tarn build --proof-only` | 709 s | 3,012 MB | `Statements.lean`, the kernel's check of the runtime |
| `lake build +Spec` | 37 s | 2,720 MB | `Spec.lean` |
| `leanchecker --fresh Spec` | 610 s | 3,176 MB | The replay of the Spec and all that it imports |
| `tarn audit` | 650 s | 3,096 MB | `leanchecker --fresh Statements` |
| `make check-ethlib-morpho` | 1,959 s | 3,324 MB | Not told apart. It repeats `tarn audit`, then replays the bridge and the Spec, each with `--fresh`. EthLib was compiled already |
| `make check-ethlib-morpho-glamsterdam` | 2,144 s | 3,245 MB | The same at the other fork |

The build looks for the code twice, without the region and with it. For gas it
took 568 s and 2,877 MB, and its proof 743 s and 3,098 MB.

Of the proof, 624 s were in the kernel on another run of the same witness. The
region is checked for each number of words that its eight callers have below it
on the stack, and these are seven: 173 s, 24 to 26 s each. That the entry with
the region does what the source does takes 116 s more, of which 27 s are for the
simpler entry in between, as there is without a region. No declaration takes
over 6 s.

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
