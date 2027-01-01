# Morpho Blue beside the original

All 28 selectors of [Morpho Blue](https://github.com/morpho-org/morpho-blue)
(Morpho Labs), under GPL-2.0-or-later. The licence is that of the original and
not of this repository: see [LICENSE](LICENSE).

[Main.lean](src/Main.lean) is the contract in Lean, with the checks, their
order, the arithmetic, the calls, the events and the revert strings of the
original. The compiler proves that the bytecode computes that source, and
[Spec.lean](src/Spec.lean) proves what the source keeps: a market never owes
more than it was supplied with, its shares are those of its accounts, and
others, whom an account has not authorized, take no supply shares from it, make
it owe no more shares, and take no collateral unless they liquidate it. The
contracts that it calls may answer anything and may call Morpho again, to any
depth. That this is the only way in which they change Morpho's storage is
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

Tarn is built with `opt = "size"`. Its default, `opt = "gas"`, takes over 5,000
bytes more for less gas and has [a table of its own](#the-build-for-gas).

| Osaka | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation transaction | **2,579,351** | 3,434,706 | 2,838,328 | 3,739,896 | -9.1% |
| supply, assets | **72,812** | 77,531 | 78,811 | 78,135 | -6.1% |
| supply, assets, with a fee | **97,691** | 103,418 | 104,970 | 104,174 | -5.5% |
| supply, assets, same block | **34,423** | 37,378 | 38,238 | 37,845 | -7.9% |
| supply, shares | **72,915** | 77,690 | 78,966 | 78,288 | -6.1% |
| supply, with a callback | **77,468** | 82,400 | 83,733 | 83,042 | -6.0% |
| withdraw, assets | **72,980** | 78,271 | 79,734 | 78,999 | -6.8% |
| withdraw, assets, same block | **36,591** | 40,117 | 41,160 | 40,708 | -8.8% |
| withdraw, shares, for another | **75,253** | 80,403 | 81,872 | 81,127 | -6.4% |
| borrow, assets | **80,644** | 87,688 | 89,507 | 88,599 | -8.0% |
| borrow, assets, same block | **44,255** | 49,534 | 50,933 | 50,308 | -10.7% |
| borrow, shares, for another | **82,884** | 89,805 | 91,645 | 90,727 | -7.7% |
| repay, assets | **72,961** | 77,494 | 78,687 | 77,953 | -5.8% |
| repay, shares, all | **73,055** | 77,653 | 78,848 | 78,112 | -5.9% |
| repay, with a callback | **77,617** | 82,386 | 83,612 | 82,871 | -5.8% |
| supplyCollateral | **28,312** | 30,126 | 30,551 | 30,251 | -6.0% |
| supplyCollateral, first | **45,412** | 47,226 | 47,651 | 47,351 | -3.8% |
| withdrawCollateral | **79,430** | 85,184 | 86,248 | 85,522 | -6.8% |
| withdrawCollateral, no debt | **71,870** | 76,599 | 77,447 | 76,804 | -6.2% |
| liquidate, collateral | **99,933** | 108,329 | 110,126 | 109,130 | -7.8% |
| liquidate, shares | **99,825** | 108,037 | 109,887 | 108,895 | -7.6% |
| liquidate, with bad debt | **101,131** | 111,436 | 114,061 | 112,793 | -9.2% |
| flashLoan | **28,232** | 30,961 | 31,344 | 31,137 | -8.8% |
| accrueInterest | **46,083** | 48,258 | 48,720 | 48,350 | -4.5% |
| accrueInterest, with a fee | **70,962** | 74,138 | 74,872 | 74,382 | -4.3% |
| accrueInterest, same block | **2,894** | 3,283 | 3,325 | 3,238 | -10.6% |
| createMarket | **171,977** | 173,668 | 174,147 | 173,799 | -1.0% |
| createMarket, no rate model | **120,310** | 121,629 | 121,975 | 121,714 | -1.1% |
| setAuthorization | **24,651** | 25,690 | 25,784 | 25,711 | -4.0% |
| setAuthorizationWithSig | **35,083** | 36,634 | 36,954 | 36,753 | -4.2% |
| setFee | **49,966** | 52,902 | 53,464 | 53,028 | -5.5% |
| setFeeRecipient | **8,574** | 9,412 | 9,527 | 9,440 | -8.9% |
| setOwner | **6,434** | 6,750 | 6,839 | 6,776 | -4.7% |
| enableIrm | **25,728** | 26,396 | 26,490 | 26,427 | -2.5% |
| enableLltv | **25,556** | 26,347 | 26,444 | 26,399 | -3.0% |
| owner | **2,281** | 2,676 | 2,692 | 2,674 | -14.7% |
| feeRecipient | **2,301** | 2,412 | 2,431 | 2,410 | -4.5% |
| position | **4,632** | 5,045 | 5,080 | 5,041 | -8.1% |
| market | **6,690** | 6,929 | 6,966 | 6,927 | -3.4% |
| idToMarketParams | **10,891** | 10,963 | 11,009 | 10,958 | -0.6% |
| isIrmEnabled | **2,414** | 2,980 | 3,011 | 2,978 | -18.9% |
| isLltvEnabled | **2,356** | 2,814 | 2,815 | 2,812 | -16.2% |
| isAuthorized | **2,574** | 2,810 | 2,857 | 2,806 | -8.3% |
| nonce | **2,392** | 2,687 | 2,715 | 2,685 | -10.9% |
| DOMAIN_SEPARATOR | **200** | 281 | 282 | 279 | -28.3% |
| extSloads, no slots | **435** | 1,039 | 1,007 | 998 | -56.4% |
| extSloads, 1 slot | **2,643** | 3,423 | 3,369 | 3,358 | -21.3% |
| extSloads, 10 slots | **22,515** | 24,880 | 24,628 | 24,599 | -8.5% |
| extSloads, 100 slots | **221,255** | 239,522 | 237,290 | 237,081 | -6.7% |
| supply, no such market, reverts | **3,019** | 3,913 | 4,054 | 3,964 | -22.8% |
| withdraw, by a stranger, reverts | **5,239** | 6,443 | 6,727 | 6,559 | -18.7% |
| withdraw, more than is there, reverts | **48,835** | 52,209 | 53,121 | 52,650 | -6.5% |
| borrow, over the limit, reverts | **60,115** | 65,997 | 67,460 | 66,666 | -8.9% |
| liquidate, a healthy position, reverts | **56,372** | 60,131 | 60,843 | 60,351 | -6.3% |
| setAuthorizationWithSig, forged, reverts | **26,110** | 27,676 | 27,834 | 27,697 | -5.7% |
| setOwner, by a stranger, reverts | **2,472** | 2,738 | 2,699 | 2,660 | -7.1% |

Under Glamsterdam the reverts before a write and the views cost what they do
under Osaka, and its table leaves them out.

| Glamsterdam | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| creation transaction | **18,209,483** | 24,387,018 | 20,035,522 | 26,583,732 | -9.1% |
| supply, assets | **204,832** | 209,551 | 210,831 | 210,155 | -2.3% |
| supply, assets, with a fee | **317,731** | 323,458 | 325,010 | 324,214 | -1.8% |
| supply, assets, same block | **63,723** | 66,678 | 67,538 | 67,145 | -4.4% |
| supply, shares | **204,935** | 209,710 | 210,986 | 210,308 | -2.3% |
| supply, with a callback | **209,988** | 214,920 | 216,253 | 215,562 | -2.3% |
| withdraw, assets | **205,000** | 210,291 | 211,754 | 211,019 | -2.5% |
| withdraw, assets, same block | **65,891** | 69,417 | 70,460 | 70,008 | -5.1% |
| withdraw, shares, for another | **207,273** | 212,423 | 213,892 | 213,147 | -2.4% |
| borrow, assets | **213,064** | 220,108 | 221,927 | 221,019 | -3.2% |
| borrow, assets, same block | **73,955** | 79,234 | 80,633 | 80,008 | -6.7% |
| borrow, shares, for another | **215,304** | 222,225 | 224,065 | 223,147 | -3.1% |
| repay, assets | **204,981** | 209,514 | 210,707 | 209,973 | -2.2% |
| repay, shares, all | **205,075** | 209,673 | 210,868 | 210,132 | -2.2% |
| repay, with a callback | **210,137** | 214,906 | 216,132 | 215,391 | -2.2% |
| supplyCollateral | **50,412** | 52,226 | 52,651 | 52,351 | -3.5% |
| supplyCollateral, first | **148,332** | 150,146 | 150,571 | 150,271 | -1.2% |
| withdrawCollateral | **211,850** | 217,604 | 218,668 | 217,942 | -2.6% |
| withdrawCollateral, no debt | **203,890** | 208,619 | 209,467 | 208,824 | -2.3% |
| liquidate, collateral | **247,253** | 255,649 | 257,446 | 256,450 | -3.3% |
| liquidate, shares | **247,145** | 255,357 | 257,207 | 256,215 | -3.2% |
| liquidate, with bad debt | **248,451** | 258,756 | 261,381 | 260,113 | -4.0% |
| flashLoan | **43,732** | 46,461 | 46,844 | 46,637 | -5.9% |
| accrueInterest | **156,003** | 158,178 | 158,640 | 158,270 | -1.4% |
| accrueInterest, with a fee | **268,902** | 272,078 | 272,812 | 272,322 | -1.2% |
| createMarket | **787,917** | 790,008 | 790,487 | 790,139 | -0.3% |
| createMarket, no rate model | **559,910** | 561,629 | 561,975 | 561,714 | -0.3% |
| setAuthorization | **112,671** | 113,710 | 113,804 | 113,731 | -0.9% |
| setAuthorizationWithSig | **130,203** | 131,854 | 132,174 | 131,973 | -1.3% |
| setFee | **159,886** | 162,822 | 163,384 | 162,948 | -1.8% |
| setFeeRecipient | **15,774** | 16,612 | 16,727 | 16,640 | -5.0% |
| setOwner | **13,634** | 13,950 | 14,039 | 13,976 | -2.3% |
| enableIrm | **113,748** | 114,416 | 114,510 | 114,447 | -0.6% |
| enableLltv | **113,576** | 114,367 | 114,464 | 114,419 | -0.7% |
| withdraw, more than is there, reverts | **60,835** | 64,209 | 65,121 | 64,650 | -5.3% |
| borrow, over the limit, reverts | **79,715** | 85,597 | 87,060 | 86,266 | -6.9% |
| liquidate, a healthy position, reverts | **68,772** | 72,531 | 73,243 | 72,751 | -5.2% |
| setAuthorizationWithSig, forged, reverts | **16,210** | 17,776 | 17,934 | 17,797 | -8.8% |

The runtime of Tarn has the 32 bytes of the domain separator, which the
constructor puts after the code. A byte of it costs 200 gas at creation under
Osaka and 1,530 under Glamsterdam.

| Bytes | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| runtime | **11,568** | 15,569 | 12,746 | 16,991 | -9.2% |
| creation | **11,730** | 16,001 | 13,149 | 17,394 | -10.8% |

What Morpho itself runs on four paths, without what its callees run. JUMPI
counts the guards and the branches.

| Opcode | Tarn | solc 0.8.19, 999999 | solc 0.8.34, 200 | solc 0.8.34, 999999 | Tarn against solc |
| --- | ---: | ---: | ---: | ---: | ---: |
| supply, assets: SLOAD | **10** | 15 | 19 | 19 | -33.3% |
| supply, assets: SSTORE | **6** | **6** | **6** | **6** | +0.0% |
| supply, assets: KECCAK256 | **4** | 14 | 15 | 15 | -71.4% |
| supply, assets: JUMPI | **39** | 89 | 89 | 89 | -56.2% |
| borrow, assets: SLOAD | **12** | 21 | 27 | 27 | -42.9% |
| borrow, assets: SSTORE | **6** | **6** | **6** | **6** | +0.0% |
| borrow, assets: KECCAK256 | **4** | 22 | 25 | 25 | -81.8% |
| borrow, assets: JUMPI | **51** | 98 | 98 | 98 | -48.0% |
| accrueInterest: SLOAD | **7** | 10 | 12 | 12 | -30.0% |
| accrueInterest: SSTORE | **3** | **3** | **3** | **3** | +0.0% |
| accrueInterest: KECCAK256 | **2** | 9 | 9 | 9 | -77.8% |
| accrueInterest: JUMPI | **22** | 34 | 34 | 34 | -35.3% |
| accrueInterest, with a fee: SLOAD | **10** | 16 | 19 | 19 | -37.5% |
| accrueInterest, with a fee: SSTORE | **5** | **5** | **5** | **5** | +0.0% |
| accrueInterest, with a fee: KECCAK256 | **4** | 14 | 15 | 15 | -71.4% |
| accrueInterest, with a fee: JUMPI | **30** | 44 | 44 | 44 | -31.8% |

### How to read them

- Every path that writes is cheaper than all three builds of the original. The
  same words of storage are written. What is saved are warm reads, hashes of
  the same key and guards, as the table above counts them.
- The creation is cheaper than all three, by 9% against the smallest of them,
  whose runtime is 1,174 bytes longer. The accrual of interest, which eight
  places of the source share, is there once: a
  [region](../../formal/Tarn/Tx/DESIGN.md#regions-in-a-project) of 958 bytes
  before other code is shared, that the build finds by itself.
- No row loses. The build finds each of the 28 methods by halves of the
  selectors, with 11 forks, so none waits for all that the list names before
  it. `DOMAIN_SEPARATOR` pays 142 of its 200 gas before its body.
- From 10 to 100 slots each slot costs `extSloads` 2,100 gas for the read and
  108 more. In the cheapest build of solc it is 261 more.
- The order of the table is the build's own. Before `extSloads` was here it was
  measured beside a table that asks for the first eight of the list one after
  another and only then searches, as this benchmark had before. Of the 51 calls
  37 cost less, by up to 227 gas. The other 14 cost more:
  `supply` 70 and `withdraw` 37, which were the first two, and `repay` 6. The
  runtime was one byte longer, and the creation cost 168 gas more under Osaka
  and 1,498 under Glamsterdam. `[weights]` in Tarn.toml would have those methods
  asked for first.
- `createMarket` gains 1% at most: it is storage, whatever compiles it.

### Where the gas goes

The gas that Morpho itself uses, without its callees, on Osaka. What is spent
up to the method is in the other columns as well, so a row adds up without
that one. The second row of a path is the cheapest build of the original.

| Path, Osaka | Code | Own gas | up to the method | SWAP, POP, DUP, PUSH | SLOAD, SSTORE | calls | hash, memory, log | jumps | computing |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| supply, assets | Tarn | 33,404 | 100 (0%) | 1,361 (4%) | 20,800 (62%) | 5,316 (16%) | 4,607 (14%) | 691 (2%) | 629 (2%) |
| supply, assets | solc 0.8.19, 999999 | 38,123 | 542 (1%) | 3,183 (8%) | 21,300 (56%) | 5,317 (14%) | 5,359 (14%) | 1,934 (5%) | 1,030 (3%) |
| borrow, assets | Tarn | 36,893 | 101 (0%) | 1,537 (4%) | 21,000 (57%) | 7,924 (21%) | 4,869 (13%) | 784 (2%) | 779 (2%) |
| borrow, assets | solc 0.8.19, 999999 | 43,937 | 278 (1%) | 4,238 (10%) | 21,900 (50%) | 7,919 (18%) | 6,091 (14%) | 2,466 (6%) | 1,323 (3%) |
| liquidate, collateral | Tarn | 41,323 | 122 (0%) | 2,184 (5%) | 21,000 (51%) | 10,632 (26%) | 5,399 (13%) | 1,126 (3%) | 982 (2%) |
| liquidate, collateral | solc 0.8.19, 999999 | 49,719 | 586 (1%) | 5,138 (10%) | 22,200 (45%) | 10,634 (21%) | 6,836 (14%) | 3,114 (6%) | 1,797 (4%) |
| DOMAIN_SEPARATOR | Tarn | 200 | 142 (71%) | 79 (40%) | 0 (0%) | 0 (0%) | 15 (8%) | 72 (36%) | 34 (17%) |
| DOMAIN_SEPARATOR | solc 0.8.34, 999999 | 279 | 210 (75%) | 108 (39%) | 0 (0%) | 0 (0%) | 24 (9%) | 102 (37%) | 45 (16%) |

### What the smallest code costs some paths

The runtime had 11,791 bytes before a hash of [a fixed number of
bytes](../../formal/Tarn/Tx/DESIGN.md) was a node of its own and before a frame
[dropped its dead words](../../docs/design/layout.md#stack-search) ahead of
sending words to memory. That took 208 off, and its creation cost 44,776 gas
less under Osaka and 321,458 under Glamsterdam. Of the 55 calls under Osaka 29
got cheaper then, by up to 168 gas for `borrow` and 132 for `withdraw`, or 309 for 100
slots of `extSloads`. Eight cost the same and 18 got dearer, all still below the
three builds of the original. Both builds are older than [the bound of a
length](#what-the-bound-of-a-length-costs):

| Path under Osaka, dearer | Before | After | More |
| --- | ---: | ---: | ---: |
| liquidate, a healthy position, reverts | 56,316 | 56,322 | 6 |
| liquidate, shares | 99,765 | 99,775 | 10 |
| isAuthorized | 2,562 | 2,574 | 12 |
| setFee | 49,939 | 49,966 | 27 |
| accrueInterest | 46,053 | 46,083 | 30 |
| accrueInterest, same block | 2,864 | 2,894 | 30 |
| accrueInterest, with a fee | 70,932 | 70,962 | 30 |
| withdraw, by a stranger, reverts | 5,207 | 5,239 | 32 |
| repay, with a callback | 77,558 | 77,593 | 35 |
| repay, assets | 72,877 | 72,914 | 37 |
| liquidate, with bad debt | 101,032 | 101,081 | 49 |
| supply, assets | 72,713 | 72,765 | 52 |
| supply, assets, same block | 34,324 | 34,376 | 52 |
| supply, assets, with a fee | 97,592 | 97,644 | 52 |
| supply, no such market, reverts | 2,900 | 2,972 | 72 |
| supply, with a callback | 77,392 | 77,471 | 79 |
| repay, shares, all | 72,928 | 73,008 | 80 |
| supply, shares | 72,783 | 72,868 | 85 |

`opt = "size"` asks for the fewest bytes and has no limit on what a call costs.
`withdraw` and `withdrawCollateral` have another layout and got cheaper. Around
them other pieces are shared: `supply` of assets pays 54 more for jumps into
them and 2 less for the rest.

### What the bound of a length costs

An array or `bytes` of 2^64 elements or more reverts before the method runs, as in
the decoder of solc. Before, only `extSloads` and what sends bytes on had that
test, in the method. The runtime had 11,583 bytes then and 11,572 after it, and
its creation cost 2,018 gas less under Osaka and 16,648 under Glamsterdam. Of
the 55 calls under Osaka 18 got dearer, all still below the three builds of the
original, 36 cost the same and one got 3 cheaper, `supply` with a callback:

| Path under Osaka, dearer | More |
| --- | ---: |
| extSloads, each of the four | 24 |
| repay, with a callback | 24 |
| supply, assets, each of the three | 47 |
| supply, shares | 47 |
| supply, no such market, reverts | 47 |
| repay, assets, and shares | 47 |
| supplyCollateral, both | 50 |
| liquidate, each of the three | 50 |
| liquidate, a healthy position, reverts | 50 |

### What the 28th method costs the others

This section compares two older builds. Without `extSloads` the build had 11,776
bytes beside the immutable word, and with it 11,759. The region is the same one,
for the same eight places. The search over the whole code ends elsewhere, with
other pieces of it shared, so the other methods moved too: of the 51 calls 19 got
cheaper, by up to 133 gas, six cost the same and 26 got dearer. All of them stayed below solc. `borrow` paid
134 of its 216 for jumps and 85 for the stack, and computed for 3 less. On the
paths that [the table above](#where-the-gas-goes) takes apart, storage and
calls cost what they did.

"Without" is what this page had before: the 27 methods that were here first, as
measured at `8e1d81ca`, before arrays could be returned and before the search
had its present [limit](#what-a-loop-costs-the-search).

| Path under Osaka, dearer | Without | With | More |
| --- | ---: | ---: | ---: |
| borrow, assets | 80,596 | 80,812 | 216 |
| borrow, assets, same block | 44,207 | 44,423 | 216 |
| supplyCollateral | 28,152 | 28,367 | 215 |
| supplyCollateral, first | 45,252 | 45,467 | 215 |
| borrow, shares, for another | 82,832 | 83,016 | 184 |
| withdrawCollateral | 79,366 | 79,525 | 159 |
| withdrawCollateral, no debt | 71,799 | 71,949 | 150 |
| borrow, over the limit, reverts | 60,051 | 60,153 | 102 |
| flashLoan | 28,208 | 28,292 | 84 |
| withdraw, assets | 73,037 | 73,112 | 75 |
| withdraw, assets, same block | 36,648 | 36,723 | 75 |
| setAuthorizationWithSig | 35,039 | 35,094 | 55 |
| enableLltv | 25,507 | 25,562 | 55 |
| setFee | 49,890 | 49,939 | 49 |
| createMarket | 171,946 | 171,988 | 42 |
| createMarket, no rate model | 120,277 | 120,319 | 42 |
| isAuthorized | 2,527 | 2,562 | 35 |
| setAuthorization | 24,621 | 24,654 | 33 |
| enableIrm | 25,702 | 25,735 | 33 |
| withdraw, shares, for another | 75,285 | 75,316 | 31 |
| setFeeRecipient | 8,548 | 8,578 | 30 |
| position | 4,602 | 4,632 | 30 |
| setAuthorizationWithSig, forged, reverts | 26,086 | 26,114 | 28 |
| setOwner, by a stranger, reverts | 2,451 | 2,472 | 21 |
| isIrmEnabled | 2,414 | 2,434 | 20 |
| feeRecipient | 2,283 | 2,301 | 18 |

### What the region costs

This section and the next two were measured before the build chose the order of
the table, with the first eight methods asked for one after another. Each build
in them has that same table. `extSloads` was not here yet.
The code for size had 11,775 bytes then without the immutable word and has
11,536 now. Without the region it had 15,135 then, and 15,952 at the last
measurement, before the table tested the length of an array.

Measured under Osaka beside the build for size without the region, which had
15,135 bytes and not 11,775. Of the 51 calls above, 31 got cheaper, by up to 679
gas, and nine cost the same. These got dearer:

| Path | More | Stack | Storage | Memory | Jumps | Computing |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| accrueInterest, same block | 58 | 25 | 0 | 0 | 9 | 24 |
| setFee | 58 | -82 | 300 | -36 | -106 | -18 |
| withdraw, assets, same block | 43 | 7 | 0 | 0 | 0 | 36 |
| idToMarketParams | 27 | 9 | 0 | 0 | 18 | 0 |
| flashLoan | 25 | 7 | 0 | 0 | 18 | 0 |
| withdraw, by a stranger, reverts | 11 | -7 | 0 | 0 | 18 | 0 |
| isLltvEnabled | 9 | 0 | 0 | 0 | 9 | 0 |
| createMarket, no rate model | 3 | 3 | 0 | 0 | 0 | 0 |
| nonce, setOwner, by a stranger too | 3 | 3 | 0 | 0 | 0 | 0 |

`accrueInterest` in the block of the last accrual has nothing to do, and still
enters the region. That computes masks and 10^18, which only the way with
interest uses, and drops its words with nine more POPs.

And `accrueInterest` reads storage 7 times and not 6. `lastUpdate` shares its
slot with `fee`, so to write one the other is read. Without the region the write
is there once for each side of `if marketParams.irm ≠ 0`, and the side that has
just read `fee` still has the word. In the region the write is there once, after
the sides meet. The side without a rate model has no such word, so the slot is
read again, for 100 gas. The way is cheaper by 198 gas all the same. `setFee`
pays that and 200 more: it writes `fee` into the slot of `lastUpdate`, which was
one write with that of the accrual and is now a read and a write of its own.

### What a name and its place cost

The reader gives a `let` that is used twice a name, and the frame is also
[laid out by first use](../../docs/design/layout.md#a-name-is-no-place). Before
both this build had 11,973 bytes, and has 11,775 now. Without the region it had
18,724 and has 15,135. Of the 51 calls 21 got cheaper, 11 cost the same and 19
got dearer. No path loads, stores, hashes or calls more: what changed is how
often a method enters shared code, and the order of the stack.

| Path, dearer | Before | Now | More | Stack | Jumps | Computing | JUMPs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| withdraw, shares, for another | 75,110 | 75,248 | 138 | 51 | 90 | -3 | 10 |
| withdraw, assets, same block | 36,503 | 36,611 | 108 | 39 | 72 | -3 | 8 |
| withdraw, by a stranger, reverts | 5,162 | 5,264 | 102 | 48 | 54 | 0 | 6 |
| withdraw, assets | 72,900 | 73,000 | 100 | 31 | 72 | -3 | 8 |
| withdraw, more than is there, reverts | 48,789 | 48,869 | 80 | 26 | 54 | 0 | 6 |
| supply, assets, same block | 34,214 | 34,280 | 66 | 41 | 36 | -11 | 4 |
| repay, assets | 72,870 | 72,929 | 59 | 34 | 36 | -11 | 4 |
| supply, assets | 72,611 | 72,669 | 58 | 33 | 36 | -11 | 4 |
| supply, assets, with a fee | 97,497 | 97,548 | 51 | 29 | 36 | -14 | 4 |
| supply, no such market, reverts | 2,890 | 2,936 | 46 | 36 | 18 | -8 | 2 |
| repay, with a callback | 77,618 | 77,641 | 23 | 19 | 18 | -14 | 2 |
| supply, with a callback | 77,359 | 77,381 | 22 | 18 | 18 | -14 | 2 |
| setFee | 50,052 | 50,074 | 22 | 4 | 18 | 0 | 2 |
| repay, shares, all | 72,976 | 72,995 | 19 | 12 | 18 | -11 | 2 |
| supply, shares | 72,717 | 72,733 | 16 | 9 | 18 | -11 | 2 |
| isAuthorized | 2,666 | 2,681 | 15 | 6 | 9 | 0 | 1 |
| createMarket | 172,109 | 172,120 | 11 | 11 | 0 | 0 | 0 |
| createMarket, no rate model | 120,445 | 120,451 | 6 | 6 | 0 | 0 | 0 |
| position | 4,738 | 4,740 | 2 | 2 | 0 | 0 | 0 |

A JUMP and its JUMPDEST are 9 gas, and an entry into shared code has two of
each. The two PUSH2 of an entry, 6 gas more, are under Stack. So four more
entries are 96 of the 100 gas that `withdraw` pays. For `supply` and `repay` two
more entries are 48 of 58 and 59, and the rest is the order of the stack.

| Path, cheaper | Before | Now | Less | Stack | Memory | Jumps | Computing | JUMPs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| liquidate, a healthy position, reverts | 56,637 | 56,403 | 234 | -103 | -63 | -54 | -14 | -6 |
| liquidate, shares | 100,072 | 99,919 | 153 | -86 | -39 | 0 | -28 | 0 |
| flashLoan | 28,382 | 28,258 | 124 | -50 | 0 | -63 | -11 | -7 |
| withdrawCollateral | 79,538 | 79,416 | 122 | -61 | 0 | -55 | -6 | -6 |
| liquidate, collateral | 100,129 | 100,038 | 91 | -51 | -15 | 0 | -25 | 0 |
| liquidate, with bad debt | 101,322 | 101,235 | 87 | -47 | -15 | 0 | -25 | 0 |
| withdrawCollateral, no debt | 71,926 | 71,849 | 77 | -40 | 0 | -37 | 0 | -4 |
| borrow, over the limit, reverts | 60,120 | 60,065 | 55 | -19 | 0 | -27 | -9 | -3 |
| borrow, assets | 80,651 | 80,610 | 41 | -14 | 0 | -18 | -9 | -2 |
| supplyCollateral | 28,229 | 28,193 | 36 | -19 | 0 | -9 | -8 | -1 |
| supplyCollateral, first | 45,329 | 45,293 | 36 | -19 | 0 | -9 | -8 | -1 |
| borrow, assets, same block | 44,254 | 44,221 | 33 | -6 | 0 | -18 | -9 | -2 |
| setAuthorizationWithSig | 35,286 | 35,266 | 20 | -2 | 0 | -18 | 0 | -2 |
| isLltvEnabled | 2,555 | 2,537 | 18 | -9 | 0 | -9 | 0 | -1 |
| isIrmEnabled | 2,607 | 2,590 | 17 | -8 | 0 | -9 | 0 | -1 |
| borrow, shares, for another | 82,861 | 82,846 | 15 | -6 | 0 | 0 | -9 | 0 |
| accrueInterest, with a fee | 71,101 | 71,086 | 15 | -12 | 0 | 0 | -3 | 0 |
| accrueInterest | 46,215 | 46,207 | 8 | -8 | 0 | 0 | 0 | 0 |
| setAuthorizationWithSig, forged, reverts | 26,319 | 26,313 | 6 | 12 | 0 | -18 | 0 | -2 |
| setFeeRecipient | 8,705 | 8,702 | 3 | -3 | 0 | 0 | 0 | 0 |
| enableIrm | 25,837 | 25,834 | 3 | -3 | 0 | 0 | 0 | 0 |

### The build for gas

`tarn build --opt gas` makes 29,105 bytes before anything is shared, and may have
24,544 beside the immutable word. Sharing alone gets it to 24,498. With the
region it has 17,199, so the build takes that one, and `tarn build --proof-only`
proves it. Gas under Osaka, the others beside the 29,105 bytes that no chain
takes:

| Path | 29,105 B | Shared, 24,498 B | With the region, 17,199 B | Size, 11,775 B |
| --- | ---: | ---: | ---: | ---: |
| supply, assets | 72,176 | +147 | -15 | +493 |
| supply, assets, same block | 33,705 | +60 | +67 | +575 |
| withdraw, assets | 72,450 | +123 | +1 | +550 |
| borrow, assets | 80,020 | +96 | +6 | +590 |
| repay, assets | 72,353 | +213 | -23 | +576 |
| withdrawCollateral | 78,963 | +192 | -16 | +453 |
| liquidate, collateral | 99,261 | +129 | +60 | +777 |
| liquidate, with bad debt | 100,296 | +162 | +57 | +939 |
| flashLoan | 28,111 | +0 | +0 | +147 |
| accrueInterest | 45,915 | +33 | +118 | +292 |
| accrueInterest, same block | 2,779 | +33 | +65 | +239 |
| createMarket | 171,916 | +60 | +0 | +204 |
| setAuthorizationWithSig | 35,213 | +27 | +0 | +53 |
| setFee | 49,489 | +147 | +359 | +585 |
| isLltvEnabled | 2,510 | +0 | +0 | +27 |
| withdraw, by a stranger, reverts | 4,987 | +75 | +72 | +277 |

With the region 31 of the 51 calls cost no more than without anything shared,
and none but these two over 75 gas more. `accrueInterest` pays 100 for the read
above, and `setFee` that and the 200 more.

The tests and the random calls [below](#what-is-checked-by-running) passed on
this build too. Its creation costs 3,803,620 gas under Osaka, and 26,966,604
under Glamsterdam.

#### Before and after a name had a place

This build had 17,333 bytes before [a name had a place](#what-a-name-and-its-place-cost),
and has 17,199 now. All 51 calls under Osaka, those that cost more in **bold**:
25 got cheaper, by up to 164 gas, 15 cost the same and 11 got dearer. The most
is 24, on the forged signature, which reverts, and 13 on a call that returns. No path has more
storage, calls or hashes. The creation costs 3,803,620 gas for 3,832,520.

| Path, build for gas | Before | Now | Change | Stack | Memory | Jumps | Computing |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| supply, assets | 72,168 | 72,161 | -7 | 6 | 0 | 0 | -13 |
| supply, assets, with a fee | 97,054 | 97,040 | -14 | 2 | 0 | 0 | -16 |
| supply, assets, same block | 33,771 | 33,772 | **+1** | 14 | 0 | 0 | -13 |
| supply, shares | 72,241 | 72,222 | -19 | -6 | 0 | 0 | -13 |
| supply, with a callback | 76,856 | 76,843 | -13 | 3 | 0 | 0 | -16 |
| withdraw, assets | 72,452 | 72,451 | -1 | 2 | 0 | 0 | -3 |
| withdraw, assets, same block | 36,055 | 36,062 | **+7** | 10 | 0 | 0 | -3 |
| withdraw, shares, for another | 74,665 | 74,666 | **+1** | 4 | 0 | 0 | -3 |
| borrow, assets | 80,040 | 80,026 | -14 | -5 | 0 | 0 | -9 |
| borrow, assets, same block | 43,643 | 43,637 | -6 | 3 | 0 | 0 | -9 |
| borrow, shares, for another | 82,253 | 82,242 | -11 | -2 | 0 | 0 | -9 |
| repay, assets | 72,351 | 72,330 | -21 | -8 | 0 | 0 | -13 |
| repay, shares, all | 72,424 | 72,408 | -16 | -3 | 0 | 0 | -13 |
| repay, with a callback | 77,039 | 77,014 | -25 | -9 | 0 | 0 | -16 |
| supplyCollateral | 27,921 | 27,898 | -23 | -17 | 0 | 0 | -6 |
| supplyCollateral, first | 45,021 | 44,998 | -23 | -17 | 0 | 0 | -6 |
| withdrawCollateral | 78,980 | 78,947 | -33 | -27 | 0 | 0 | -6 |
| withdrawCollateral, no debt | 71,459 | 71,440 | -19 | -19 | 0 | 0 | 0 |
| liquidate, collateral | 99,413 | 99,321 | -92 | -52 | -15 | 0 | -25 |
| liquidate, shares | 99,356 | 99,202 | -154 | -87 | -39 | 0 | -28 |
| liquidate, with bad debt | 100,441 | 100,353 | -88 | -48 | -15 | 0 | -25 |
| flashLoan | 28,130 | 28,111 | -19 | -8 | 0 | 0 | -11 |
| accrueInterest | 46,041 | 46,033 | -8 | -8 | 0 | 0 | 0 |
| accrueInterest, with a fee | 70,927 | 70,912 | -15 | -12 | 0 | 0 | -3 |
| accrueInterest, same block | 2,844 | 2,844 | 0 | 0 | 0 | 0 | 0 |
| createMarket | 171,912 | 171,916 | **+4** | 4 | 0 | 0 | 0 |
| createMarket, no rate model | 120,274 | 120,285 | **+11** | 11 | 0 | 0 | 0 |
| setAuthorization | 24,763 | 24,766 | **+3** | 3 | 0 | 0 | 0 |
| setAuthorizationWithSig | 35,200 | 35,213 | **+13** | 13 | 0 | 0 | 0 |
| setFee | 49,849 | 49,848 | -1 | -1 | 0 | 0 | 0 |
| setFeeRecipient | 8,641 | 8,644 | **+3** | 3 | 0 | 0 | 0 |
| setOwner | 6,534 | 6,534 | 0 | 0 | 0 | 0 | 0 |
| enableIrm | 25,784 | 25,787 | **+3** | 3 | 0 | 0 | 0 |
| enableLltv | 25,697 | 25,697 | 0 | 0 | 0 | 0 | 0 |
| owner | 2,464 | 2,464 | 0 | 0 | 0 | 0 | 0 |
| feeRecipient | 2,428 | 2,428 | 0 | 0 | 0 | 0 | 0 |
| position | 4,718 | 4,718 | 0 | 0 | 0 | 0 | 0 |
| market | 6,857 | 6,857 | 0 | 0 | 0 | 0 | 0 |
| idToMarketParams | 11,021 | 11,021 | 0 | 0 | 0 | 0 | 0 |
| isIrmEnabled | 2,546 | 2,546 | 0 | 0 | 0 | 0 | 0 |
| isLltvEnabled | 2,510 | 2,510 | 0 | 0 | 0 | 0 | 0 |
| isAuthorized | 2,595 | 2,595 | 0 | 0 | 0 | 0 | 0 |
| nonce | 2,520 | 2,520 | 0 | 0 | 0 | 0 | 0 |
| DOMAIN_SEPARATOR | 354 | 354 | 0 | 0 | 0 | 0 | 0 |
| supply, no such market, reverts | 2,806 | 2,791 | -15 | 4 | 0 | -9 | -10 |
| withdraw, by a stranger, reverts | 5,059 | 5,059 | 0 | 9 | 0 | -9 | 0 |
| withdraw, more than is there, reverts | 48,547 | 48,552 | **+5** | 5 | 0 | 0 | 0 |
| borrow, over the limit, reverts | 59,652 | 59,621 | -31 | -13 | 0 | -9 | -9 |
| liquidate, a healthy position, reverts | 56,290 | 56,126 | -164 | -78 | -63 | -9 | -14 |
| setAuthorizationWithSig, forged, reverts | 26,223 | 26,247 | **+24** | 15 | 0 | 9 | 0 |
| setOwner, by a stranger, reverts | 2,584 | 2,584 | 0 | 0 | 0 | 0 | 0 |

On each path that returns and got dearer, what grew is the stack: a SWAP, DUP,
POP or PUSH more. The forged signature also has one JUMP more, into shared code.

These rows can move since the two builds are not two answers to one search. The
reader makes another graph of the same source now, with a `let` that is used
twice there once, and no search has the old code to compare with. Of the new
graph it compares two orders, for the whole contract and not for each method:

- The order by first use is the reference. It puts a word where a source without
  names would have it, so that where a `let` stands decides nothing.
- The graph's own order replaces it only if no way through any method costs more.
  Here it does not: before anything is shared it has 30,674 bytes and 16,682 gas
  on the costliest way by the model, and the order by first use 29,105 and 13,911.

So the rule holds a name to what the same source costs without one, in the same
compiler. [tests/names](../../tests/names/README.md) has one method both ways and
asks for the same gas on each path. The rule does not hold each path to an older
compiler. That is what this table is for.

## What is checked by running

- `make compare` sends 20,013 random calls to Tarn and to each of the three
  builds of the original, under both forks: 120,078 comparisons of the status,
  the returned bytes, the logs and the storage of Morpho and of all that it
  calls, and none differs. The callees are the mocks, among them tokens that
  refuse, answer nothing or have no code. Each run has the same calls, and the
  table below says how they end.
- `make suite` runs the original's own Foundry tests on the proved bytes: 139
  pass and none fails. They read storage through `extSloads` of these bytes. The
  same 139 pass on the bytes of solc.
- `make check` compares the storage layout with
  [storage.lock.json](storage.lock.json).

Both decoders refuse an array or `bytes` of 2^64 elements or more. Of offsets and
padding Tarn's is the stricter: an offset that is no multiple of 32, or `bytes`
whose padding to whole words is cut off, reverts here and not in the original
([External.lean](../../formal/Tarn/Tx/External.lean)). The calldata of a standard
encoder has neither.

| Random calls | Return | Revert |
| --- | ---: | ---: |
| supply | 1,264 | 2,002 |
| withdraw | 557 | 742 |
| borrow | 1,116 | 1,534 |
| repay | 297 | 1,048 |
| supplyCollateral | 1,252 | 1,428 |
| withdrawCollateral | 202 | 453 |
| liquidate | 88 | 2,640 |
| of these, with bad debt | 31 | |
| flashLoan | 241 | 423 |
| setAuthorizationWithSig | 610 | 741 |
| setAuthorization | 165 | 435 |
| accrueInterest | 603 | 66 |
| createMarket | 8 | 697 |
| setFee | 182 | 161 |
| setFeeRecipient | 55 | 32 |
| setOwner | 58 | 34 |
| enableIrm | 7 | 76 |
| enableLltv | 64 | 24 |
| the eleven views | 634 | 10 |
| no such method | 0 | 64 |
| all | 7,403 | 12,610 |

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

[Spec.lean](src/Spec.lean) lists the public statements and checks their
axioms together. [Model](src/Spec/Model.lean) defines the readers, calls and
invariants. The proofs cover [storage steps](src/Spec/Steps.lean),
[successful calls](src/Spec/Liveness.lean), [invariants](src/Spec/Invariants.lean)
and [runtime behavior](src/Spec/Runtime.lean).

The premises of `kept`, `solvent`, `nonce_rises`, `owner_stays` and
`runtime_kept` now name a finite `Site`. The watched market must match the
site and the current fee recipient must be listed. Each call, including a
callback, must be `Clean`. This includes `Meets`, so a change of fee
recipient keeps it on the list. The position checks cover listed accounts
and the account named in the calldata. They no longer quantify over every
possible address.

`kept` and its bytecode lift `runtime_kept` preserve all three parts of
`Sound`. The solvency proof uses the site's asset inequality. For
`nonce_rises`, a signed update may hit the watched nonce if it increases
it. Other writes must miss that nonce. For `owner_stays`, writes outside
the owner slot preserve the owner and the current owner must be excluded
as a caller. None of these conditional results proves that Keccak-256
separates the slots.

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
| `premises_hold` | One concrete call, state, watch and site satisfy the joint premises under a toy hash, including the fee recipient condition |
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
- That slots differ is a premise here (`SlotsApart w.spans`, `Meets`, for one market and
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
| ConsistentState `nonceCannotDecrease` | `nonce_rises` | Ours is weaker: the nonce never falls. Theirs is that one call raises it by one at most. `Clean` includes `Meets` and the finite checks for the watched nonce |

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

- `SlotsApart w.spans` separates the owner slot from the other ranges and those ranges from one another.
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

The audit was not run on today's runtime of 11,568 bytes. At Osaka it was last
run on [the older one of 11,791 bytes](#what-the-smallest-code-costs-some-paths),
`extSloads` among its methods, in the order of the build and with the region, and
proved this of those. Their table has 739 labels at 460 places. The walk that
finds as many in them for Glamsterdam takes 6,216 words of at most
4,194,304 (0.148%), so no pass is needed before it. At Glamsterdam the audit was
last run on 11,944 bytes, the source without `extSloads` in the order of the
build before [a name had a place](#before-and-after-a-name-had-a-place), and
proved it of those. No CI job runs these two audits.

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
- That the slots at hand are distinct is a hypothesis, expressed by `SlotsApart w.spans`, `Watch.Apart` where applicable, and `Clean` or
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
ran other work beside it, builds of Lean too. The memory is the peak of all
processes of a stage together. The first four rows are of today's runtime. The
EthLib audit at Osaka is of the one before it, and the others are of one without
`extSloads`.

| Stage | Time | Peak memory | Where the peak is |
| --- | ---: | ---: | --- |
| `make check` | 2,984 s | 3,347 MB | The three stages below, run one by one and added up, without the storage lock |
| `tarn build --no-verify` | 1,641 s | 3,078 MB | The search over the code, with the reader's Lean process still there |
| `tarn build --proof-only` | 1,298 s | 3,347 MB | `Statements.lean`, the kernel's check of the runtime |
| `lake build +Spec` | 45 s | 2,857 MB | `Spec.lean` |
| `leanchecker --fresh Spec` | 686 s | 2,937 MB | The replay of the Spec and all that it imports |
| `tarn audit` | 677 s | 2,748 MB | `leanchecker --fresh Statements` |
| `make check-ethlib-morpho` | 2,697 s | 3,626 MB | Not told apart. It repeats `tarn audit`, then replays the bridge and the Spec, each with `--fresh`. EthLib was compiled already |
| `make check-ethlib-morpho-glamsterdam` | 2,246 s | 3,292 MB | The same at the other fork, on the runtime of 11,944 bytes |

For gas the build took 805 s and 3,064 MB, and its proof 682 s and 2,892 MB.

### What a loop costs the search

`extSloads` has the first loop of this contract, and a frame with a loop has more
[schedules to try](../../docs/design/layout.md#what-the-search-does-not-repeat).
The search with the region, run by itself, takes 279 s of processor time. Today's
optimizer takes 136 s for the graph of the 27 methods, from the build of 11,775
bytes before it chose the order of the table. When every method still had the
widest schedule beside a loop the 28 took 1,717 s, and the whole build 4,589 s
for the same bytes.

### The three passes of the search

Measured before `extSloads` was here. The build looks for the code twice,
without the region and with it. Before a name had a place each of the two was
one pass, and is three now. With two threads and nothing but the search:

| Pass | Without the region | With it | Before |
| --- | ---: | ---: | --- |
| `structured`, the graph's order | 115 s | 68 s | The one pass that ran: 115 s and 46 s |
| `structured`, by first use | 116 s | 74 s | Not there |
| `simplified`, by first use | 150 s | 41 s | Not there |
| all | 382 s | 187 s | |

`simplified` is the graph after its arithmetic is made shorter. In the graph's
order it cannot be laid out, then as now: the trace says `requires grouped test 5`
or `12`, which takes no time, and the search ended there. By first use it can be
laid out, so it gets a search of its own. That is the longest of the three
without the region, and its code is taken in neither case. The other 4 to 5 s
are for the region itself.

The table is from one more run of the same search, whose trace had the time on
each line. The run before it took 374 s and 183 s.

Of the proof of the code of 11,973 bytes, 709 s, 624 s were in the kernel. The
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
make audit      # And `tarn audit`: 97 pins and a fresh replay of the proofs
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
