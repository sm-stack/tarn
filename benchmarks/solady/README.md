# Eight libraries of Solady beside the original

`FixedPointMathLib`, `LibBit`, `MerkleProofLib`, `DateTimeLib`, `ECDSA`,
`EfficientHashLib`, `LibSort` and `Base64` of
[Solady](https://github.com/Vectorized/solady) in Lean, as eight contracts. Each
function of the original's library is one external method, and a Solidity
contract with the same methods over the original's libraries stands beside it.
The licence is MIT, that of the original: see [LICENSE](LICENSE).

The SHA2-256 helpers of `EfficientHashLib` are a ninth contract, [sha2](sha2/src/Main.lean),
built as one without storage. [What it does](#sha2) is in a section of its own.

Six contracts with storage, `Ownable`, `OwnableRoles`, `ERC20`, `WETH`, `ERC721` and
`ERC4626`, are here as well. [STATEFUL.md](STATEFUL.md) is about them, and this page about
the libraries.

The original is pinned at `213c210e269b143b8e5728ac823aa71dbad2719d`.

| Contract | Functions | Claims about the bytes |
| --- | --- | --- |
| [fixed-point](fixed-point/formal/Main.lean) | `mulWad`, `mulWadUp`, `divWad`, `divWadUp`, `fullMulDiv`, `fullMulDivUp`, `sqrt`, `expWad`, `lnWad`, `rpow` | [Spec.lean](fixed-point/formal/Spec.lean): the first seven are exact |
| [bit](bit/formal/Main.lean) | `fls`, `clz`, `ffs`, `popCount`, `countZeroBytes`, `isPo2`, `reverseBits`, `reverseBytes`, `commonBitPrefix`, `commonNibblePrefix`, `commonBytePrefix` | [Spec.lean](bit/formal/Spec.lean): six of the eleven |
| [merkle](merkle/formal/Main.lean) | `verify`, `verifyCalldata` | [Spec.lean](merkle/formal/Spec.lean): both |
| [date-time](date-time/formal/Main.lean) | `dateToEpochDay`, `epochDayToDate`, `dateToTimestamp`, `timestampToDate`, `isLeapYear`, `daysInMonth`, `weekday`, `isSupportedDate` | [Spec.lean](date-time/formal/Spec.lean): both round trips and the last four |
| [ecdsa](ecdsa/formal/Main.lean) | `recover` and `tryRecover` in four forms each, `toEthSignedMessageHash` of a word and of bytes, `canonicalHash` in four forms | [Spec.lean](ecdsa/formal/Spec.lean): all 14 |
| [hash](hash/formal/Main.lean) | `hash` of 1 to 14 words and of `bytes32[]`, `eq` both ways, `hash` and `hashCalldata` of bytes and of a part of them | [Spec.lean](hash/formal/Spec.lean): all 23 |
| [sort](sort/formal/Main.lean) | `isSorted`, `isSortedAndUniquified`, `searchSorted`, `inSorted`, `insertionSort`, `sort`, `hasDuplicate`, `copy`, `reverse`, `uniquifySorted`, `difference`, `intersection`, `union` | [Spec.lean](sort/formal/Spec.lean): all 13 |
| [base64](base64/formal/Main.lean) | `encode` in three forms and `decode` | [Spec.lean](base64/formal/Spec.lean) proves all four |

`rpow` is in FixedPointMathLib in the original too, not in LibBit. The other
functions of these libraries, such as `cbrt`, `log2` or those of `bytes` in
memory, are not here. The other omissions are as follows.

- `ECDSA`: `emptySignature`, which makes an argument for a call inside of
  Solidity.
- `EfficientHashLib`: `malloc`, `set` and `free`, which are about the memory of
  a caller in Solidity. `sha2` is [below](#sha2). The overloads of `uint256` are the same
  functions as those of `bytes32`.
- `LibSort`: `groupSum`, `clean` and the overloads of `int256[]`, `address[]` and
  `bytes32[]`. `groupSum` puts one array in order and moves and adds up a second
  one with it, and a method of Tarn has [one array in memory at a
  time](../../docs/user-guide.md#an-array-in-memory). `clean` clears the upper bits
  of addresses that assembly wrote. The decoder of a call refuses such bits, so as
  a method it would return what it was given.

## Four builds of the original

| Build | Compiler | Libraries |
| --- | --- | --- |
| upstream | solc 0.8.36 without the IR, for Paris: the profile `default` of Solady's foundry.toml | `src/utils` |
| osaka | solc 0.8.36 without the IR, for Osaka: its profile `post_osaka` | `src/utils/clz` where there is one |
| ir | solc 0.8.34 via IR, for Osaka | `src/utils` |
| ir-clz | solc 0.8.34 via IR, for Osaka | `src/utils/clz` where there is one |

Without the IR solc finds the stack too deep for `hash` of 13 and of 14 words,
so upstream and osaka are without these two, in the tables of gas and in their
size.

All have 1,000 optimizer runs, as Solady sets, and so does Tarn. None has
metadata. The libraries of `src/utils/clz` use CLZ (EIP-7939) as the Lean does,
so no gain below is that opcode against a binary search: each row is compared
with the lowest of the four.

## Results

Gas of one call from another contract, less that of the same call to a code that
is only STOP, with both accounts warm. **Bold** is the lower of Tarn and the
lowest of the original's builds.

The last three columns are without what each entry spends to find the method,
which is the order of a table and says nothing of the function: the same calls,
less the gas up to and with the jump to the method (`make entry`). The lowest
there is of the build with the least gas in that column.

Of the 31 methods of the first four contracts Tarn is lower in every row of 25
as called, and of 29 with the method alone. That is 46 and 49 of 59 rows. Four
of these have the same gas as the one above them, since the call takes the same
path: `sqrt` of 256 bits, `expWad` and `lnWad` below 1 and `rpow` with exponent
1.

Of 46 of the 50 methods of ECDSA, EfficientHashLib and LibSort it is lower in
each of the 103 rows, as called and with the method alone. The tables leave out 11
of these, LibSort with 2 elements and one more with none.

For the four other methods of LibSort, Tarn costs less in 24 of 44 rows,
both ways. **From 10 elements on, `sort` costs up to 4.0 times as much as
the original for arrays in no order and up to 9.6 times as much for arrays
in reverse order. `hasDuplicate` costs less at zero and two elements and up to
1.5 times as much from ten elements on.**

Of the 16 rows of Base64 it is lower in eight, as called and with the method
alone. These are both empty inputs, the three encodings of one group and
the three decodings of four characters.
The rows Tarn loses are in the tables and [below](#where-tarn-loses).

### FixedPointMathLib

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mulWad | **133** | 461 | 455 | 438 | 438 | -69.6% | **100** | 167 | -40.1% |
| mulWad, too large, reverts | **139** | 398 | 391 | 432 | 432 | -64.5% | **106** | 161 | -34.2% |
| mulWadUp | **180** | 439 | 435 | 421 | 421 | -57.2% | **125** | 191 | -34.6% |
| divWad | **176** | 462 | 457 | 331 | 331 | -46.8% | **99** | 167 | -40.7% |
| divWad by 0, reverts | **163** | 374 | 368 | 306 | 306 | -46.7% | **86** | 142 | -39.4% |
| divWadUp | **223** | 465 | 460 | 439 | 439 | -49.2% | **124** | 187 | -33.7% |
| fullMulDiv, of 256 bits | **287** | 485 | 480 | 441 | 441 | -34.9% | **122** | 233 | -47.6% |
| fullMulDiv, of 512 bits | **602** | 832 | 824 | 759 | 759 | -20.7% | **437** | 551 | -20.7% |
| fullMulDiv, too large, reverts | **347** | 498 | 490 | 514 | 514 | -29.2% | **182** | 306 | -40.5% |
| fullMulDivUp, of 256 bits | **363** | 572 | 566 | 479 | 479 | -24.2% | **176** | 293 | -39.9% |
| fullMulDivUp, of 512 bits | **664** | 919 | 910 | 797 | 797 | -16.7% | **477** | 611 | -21.9% |
| sqrt | 445 | 617 | 487 | 484 | 363 | +22.6% | **217** | 243 | -10.7% |
| sqrt, of 256 bits | 445 | 617 | 487 | 484 | 363 | +22.6% | **217** | 243 | -10.7% |
| expWad | **493** | 726 | 721 | 528 | 528 | -6.6% | **372** | 452 | -17.7% |
| expWad, below 1 | **493** | 726 | 721 | 528 | 528 | -6.6% | **372** | 452 | -17.7% |
| expWad, 0 | **194** | 366 | 362 | 212 | 212 | -8.5% | **73** | 136 | -46.3% |
| expWad, too large, reverts | 219 | 323 | 318 | 214 | 214 | +2.3% | **98** | 138 | -29.0% |
| lnWad | **531** | 858 | 725 | 669 | 533 | -0.4% | **388** | 435 | -10.8% |
| lnWad, below 1 | **531** | 858 | 725 | 669 | 533 | -0.4% | **388** | 435 | -10.8% |
| lnWad of 0, reverts | 214 | 427 | 313 | 303 | 189 | +13.2% | **71** | 91 | -22.0% |
| rpow, exponent 0 | **374** | 536 | 531 | 394 | 394 | -5.1% | **165** | 252 | -34.5% |
| rpow, exponent 1 | **374** | 536 | 531 | 394 | 394 | -5.1% | **165** | 252 | -34.5% |
| rpow, exponent 255 | 2047 | 2153 | 2148 | 1990 | 1990 | +2.9% | **1838** | 1848 | -0.5% |
| rpow, exponent 256 | 1747 | 1796 | 1791 | 1539 | 1539 | +13.5% | 1538 | **1397** | +10.1% |
| rpow, exponent 511 | 2286 | 2384 | 2379 | 2218 | 2218 | +3.1% | 2077 | **2076** | +0.05% |
| rpow, exponent 512 | 1909 | 1943 | 1938 | 1670 | 1670 | +14.3% | 1700 | **1528** | +11.3% |

### LibBit

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| fls | **167** | 477 | 346 | 357 | 235 | -28.9% | **77** | 107 | -28.0% |
| clz | **163** | 505 | 342 | 391 | 228 | -28.5% | **51** | 78 | -34.6% |
| ffs | **183** | 447 | 387 | 267 | 228 | -19.7% | **92** | 122 | -24.6% |
| popCount | 255 | 418 | 414 | 252 | 252 | +1.2% | **142** | 170 | -16.5% |
| countZeroBytes | **222** | 409 | 406 | 294 | 294 | -24.5% | **88** | 122 | -27.9% |
| isPo2 | **159** | 405 | 401 | 406 | 406 | -60.3% | **73** | 105 | -30.5% |
| reverseBits | **381** | 731 | 727 | 688 | 688 | -44.6% | **282** | 450 | -37.3% |
| reverseBytes | **308** | 545 | 542 | 512 | 512 | -39.8% | **187** | 318 | -41.2% |
| commonBitPrefix | **226** | 552 | 382 | 526 | 360 | -37.2% | **83** | 144 | -42.4% |
| commonNibblePrefix | **204** | 558 | 388 | 582 | 416 | -47.4% | **96** | 156 | -38.5% |
| commonBytePrefix | **222** | 595 | 410 | 604 | 438 | -45.9% | **95** | 156 | -39.1% |

### MerkleProofLib

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| verify, 0 levels | **293** | 678 | 672 | 470 | 470 | -37.7% | **260** | 388 | -33.0% |
| verify, 1 level | **447** | 924 | 917 | 718 | 718 | -37.7% | **414** | 636 | -34.9% |
| verify, 2 levels | **600** | 1139 | 1131 | 913 | 913 | -34.3% | **567** | 831 | -31.8% |
| verify, 3 levels | **753** | 1354 | 1345 | 1108 | 1108 | -32.0% | **720** | 1026 | -29.8% |
| verify, 4 levels | **906** | 1569 | 1559 | 1303 | 1303 | -30.5% | **873** | 1221 | -28.5% |
| verify, 10 levels | **1822** | 2859 | 2843 | 2473 | 2473 | -26.3% | **1789** | 2391 | -25.2% |
| verify, 32 levels | **5162** | 7591 | 7553 | 6765 | 6765 | -23.7% | **5129** | 6683 | -23.3% |
| verifyCalldata, 0 levels | **309** | 565 | 558 | 348 | 348 | -11.2% | 257 | **245** | +4.9% |
| verifyCalldata, 1 level | **463** | 709 | 701 | 508 | 508 | -8.9% | 411 | **405** | +1.5% |
| verifyCalldata, 2 levels | **616** | 831 | 822 | 632 | 632 | -2.5% | 564 | **529** | +6.6% |
| verifyCalldata, 3 levels | 769 | 953 | 943 | 756 | 756 | +1.7% | 717 | **653** | +9.8% |
| verifyCalldata, 4 levels | 922 | 1075 | 1064 | 880 | 880 | +4.8% | 870 | **777** | +12.0% |
| verifyCalldata, 10 levels | 1838 | 1807 | 1790 | 1624 | 1624 | +13.2% | 1786 | **1521** | +17.4% |
| verifyCalldata, 32 levels | 5178 | 4491 | 4452 | 4352 | 4352 | +19.0% | 5126 | **4249** | +20.6% |

### DateTimeLib

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| dateToEpochDay | **231** | 505 | 500 | 367 | 367 | -37.1% | **192** | 285 | -32.6% |
| epochDayToDate | **357** | 687 | 684 | 532 | 532 | -32.9% | **296** | 404 | -26.7% |
| dateToTimestamp | **283** | 546 | 541 | 405 | 405 | -30.1% | **200** | 299 | -33.1% |
| timestampToDate | **412** | 797 | 787 | 606 | 606 | -32.0% | **307** | 412 | -25.5% |
| isLeapYear | **207** | 335 | 332 | 303 | 303 | -31.7% | **80** | 131 | -38.9% |
| daysInMonth | **259** | 404 | 400 | 377 | 377 | -31.3% | **110** | 161 | -31.7% |
| weekday | **245** | 389 | 386 | 336 | 336 | -27.1% | **74** | 101 | -26.7% |
| isSupportedDate | **356** | 574 | 568 | 408 | 408 | -12.7% | **166** | 258 | -35.7% |

### ECDSA

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| recover, 65 bytes | **3602** | 4063 | 4052 | 3830 | 3830 | -6.0% | **3511** | 3732 | -5.9% |
| recover, 64 bytes | **3616** | 4064 | 4054 | 3834 | 3834 | -5.7% | **3525** | 3736 | -5.6% |
| recover, 63 bytes, reverts | **343** | 752 | 744 | 598 | 598 | -42.6% | **252** | 500 | -49.6% |
| recoverCalldata, 65 bytes | **3622** | 3927 | 3915 | 3901 | 3901 | -7.2% | **3511** | 3561 | -1.4% |
| recoverCalldata, 64 bytes | **3636** | 3952 | 3941 | 3926 | 3926 | -7.4% | **3525** | 3586 | -1.7% |
| recover of r and vs | **3386** | 3687 | 3678 | 3644 | 3644 | -7.1% | **3296** | 3370 | -2.2% |
| recover of v, r and s | **3407** | 3715 | 3705 | 3676 | 3676 | -7.3% | **3295** | 3380 | -2.5% |
| recover of v, r and s, no signer, reverts | **3404** | 3603 | 3593 | 3641 | 3641 | -5.3% | **3292** | 3345 | -1.6% |
| tryRecover, 65 bytes | **3624** | 4055 | 4044 | 4072 | 4072 | -10.4% | **3493** | 3754 | -7.0% |
| tryRecover, 64 bytes | **3638** | 4056 | 4046 | 4076 | 4076 | -10.1% | **3507** | 3758 | -6.7% |
| tryRecover, 63 bytes | **380** | 837 | 830 | 849 | 849 | -54.2% | **249** | 531 | -53.1% |
| tryRecoverCalldata, 65 bytes | **3606** | 3923 | 3911 | 3763 | 3763 | -4.2% | **3494** | 3577 | -2.3% |
| tryRecoverCalldata, 64 bytes | **3620** | 3948 | 3937 | 3788 | 3788 | -4.4% | **3508** | 3602 | -2.6% |
| tryRecover of r and vs | **3392** | 3642 | 3633 | 3498 | 3498 | -3.0% | **3279** | 3356 | -2.3% |
| tryRecover of v, r and s | **3391** | 3760 | 3750 | 3486 | 3486 | -2.7% | **3278** | 3366 | -2.6% |
| tryRecover of v, r and s, no signer | **3391** | 3760 | 3750 | 3486 | 3486 | -2.7% | **3278** | 3366 | -2.6% |
| toEthSignedMessageHash of a word | **253** | 450 | 446 | 346 | 346 | -26.9% | **122** | 138 | -11.5% |
| toEthSignedMessageHash, 5 bytes | **456** | 894 | 885 | 832 | 832 | -45.2% | **344** | 602 | -42.9% |
| toEthSignedMessageHash, 50 bytes | **533** | 977 | 968 | 929 | 929 | -42.6% | **421** | 699 | -39.8% |
| toEthSignedMessageHash, 500 bytes | **760** | 1210 | 1201 | 1176 | 1176 | -35.4% | **648** | 946 | -31.5% |
| toEthSignedMessageHash, 5000 bytes | **2562** | 3018 | 3009 | 2998 | 2998 | -14.5% | **2450** | 2768 | -11.5% |
| toEthSignedMessageHash, 50000 bytes | **24225** | 24712 | 24703 | 24706 | 24706 | -1.9% | **24113** | 24476 | -1.5% |
| toEthSignedMessageHash, 500000 bytes | **665152** | 665916 | 665907 | 665924 | 665924 | -0.1% | **665040** | 665694 | -0.1% |
| canonicalHash, 65 bytes | **526** | 913 | 904 | 686 | 686 | -23.3% | **394** | 610 | -35.4% |
| canonicalHash, 65 bytes, the higher s | **537** | 940 | 931 | 719 | 719 | -25.3% | **405** | 643 | -37.0% |
| canonicalHash, 64 bytes | **547** | 945 | 936 | 730 | 730 | -25.1% | **415** | 654 | -36.5% |
| canonicalHash, 63 bytes | **457** | 972 | 963 | 752 | 752 | -39.2% | **325** | 676 | -51.9% |
| canonicalHashCalldata, 65 bytes | **524** | 831 | 821 | 799 | 799 | -34.4% | **394** | 440 | -10.5% |
| canonicalHashCalldata, 64 bytes | **545** | 869 | 859 | 849 | 849 | -35.8% | **415** | 490 | -15.3% |
| canonicalHash of r and vs | **291** | 494 | 490 | 445 | 445 | -34.6% | **160** | 193 | -17.1% |
| canonicalHash of v, r and s | **319** | 598 | 590 | 392 | 392 | -18.6% | **172** | 228 | -24.5% |
| canonicalHash of v, r and s, the higher s | **328** | 629 | 621 | 433 | 433 | -24.2% | **181** | 269 | -32.7% |

Most of `recover` is the call of the precompile, 3,000 gas for its work.

### EfficientHashLib

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| hash, 1 word | **194** | 393 | 390 | 638 | 638 | -50.3% | **92** | 122 | -24.5% |
| hash, 2 words | **217** | 471 | 467 | 348 | 348 | -37.6% | **113** | 140 | -19.2% |
| hash, 3 words | **237** | 538 | 533 | 653 | 653 | -55.5% | **134** | 181 | -25.9% |
| hash, 4 words | **258** | 571 | 565 | 460 | 460 | -43.9% | **155** | 208 | -25.4% |
| hash, 5 words | **281** | 600 | 594 | 333 | 333 | -15.6% | **176** | 235 | -25.1% |
| hash, 6 words | **322** | 646 | 638 | 712 | 712 | -49.5% | **197** | 262 | -24.8% |
| hash, 7 words | **343** | 696 | 688 | 585 | 585 | -41.4% | **218** | 289 | -24.5% |
| hash, 8 words | **382** | 723 | 714 | 590 | 590 | -35.3% | **238** | 316 | -24.6% |
| hash, 9 words | **386** | 795 | 785 | 529 | 529 | -27.0% | **260** | 343 | -24.1% |
| hash, 10 words | **385** | 822 | 811 | 710 | 710 | -45.8% | **281** | 370 | -24.0% |
| hash, 11 words | **446** | 871 | 859 | 627 | 627 | -28.9% | **301** | 397 | -24.1% |
| hash, 12 words | **447** | 940 | 927 | 962 | 962 | -51.8% | **323** | 424 | -23.8% |
| hash, 13 words | **448** | none | none | 571 | 571 | -21.5% | **344** | 451 | -23.7% |
| hash, 14 words | **491** | none | none | 642 | 642 | -23.5% | **365** | 478 | -23.6% |
| hash of bytes32[], 0 | **422** | 723 | 720 | 565 | 565 | -25.3% | **277** | 423 | -34.5% |
| hash of bytes32[], 1 | **431** | 819 | 816 | 639 | 639 | -32.6% | **286** | 497 | -42.5% |
| hash of bytes32[], 8 | **515** | 1491 | 1488 | 1157 | 1157 | -55.5% | **370** | 1015 | -63.5% |
| hash of bytes32[], 32 | **805** | 3797 | 3794 | 2935 | 2935 | -72.6% | **660** | 2793 | -76.4% |
| eq of a word and bytes | **361** | 831 | 825 | 866 | 866 | -56.2% | **258** | 460 | -43.9% |
| eq of a word and bytes, another length | **361** | 837 | 831 | 872 | 872 | -56.6% | **258** | 466 | -44.6% |
| eq of bytes and a word | **383** | 848 | 842 | 888 | 888 | -54.5% | **258** | 460 | -43.9% |
| hash, 256 bytes | **473** | 883 | 878 | 915 | 915 | -46.1% | **347** | 553 | -37.2% |
| hash, 256 bytes from 100 | **525** | 941 | 935 | 983 | 983 | -43.9% | **372** | 599 | -37.9% |
| hash, 256 bytes from 300 | **417** | 911 | 905 | 953 | 953 | -53.9% | **264** | 569 | -53.6% |
| hash, 256 bytes from 100 to 200 | **520** | 988 | 981 | 707 | 707 | -26.4% | **387** | 631 | -38.6% |
| hash, 256 bytes from 100 to 300 | **534** | 994 | 987 | 713 | 713 | -25.1% | **401** | 637 | -37.0% |
| hashCalldata, 256 bytes | **489** | 775 | 768 | 700 | 700 | -30.1% | **344** | 382 | -9.9% |
| hashCalldata, 256 bytes from 100 | **524** | 834 | 826 | 970 | 970 | -36.6% | **372** | 413 | -9.9% |
| hashCalldata, 256 bytes from 300 | **416** | 777 | 769 | 913 | 913 | -45.9% | **264** | 356 | -25.8% |
| hashCalldata, 256 bytes from 100 to 200 | **540** | 875 | 866 | 930 | 930 | -37.6% | **387** | 436 | -11.2% |
| hashCalldata, 256 bytes from 100 to 300 | **554** | 887 | 878 | 942 | 942 | -36.9% | **401** | 448 | -10.5% |

### LibSort

The number is that of the elements, all in order. "And as many" is a second
array of the same length, whose elements are in part those of the first.

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| isSorted, 0 | **309** | 752 | 748 | 656 | 656 | -52.8% | **231** | 426 | -45.8% |
| isSortedAndUniquified, 0 | **309** | 752 | 748 | 589 | 589 | -47.5% | **231** | 425 | -45.6% |
| searchSorted, 0 | **449** | 1002 | 989 | 790 | 790 | -43.1% | **349** | 582 | -40.0% |
| inSorted, 0 | **398** | 1011 | 998 | 689 | 689 | -42.2% | **298** | 547 | -45.5% |
| reverse, 0 | **368** | 870 | 866 | 853 | 853 | -56.8% | **269** | 535 | -49.7% |
| uniquifySorted, 0 | **375** | 892 | 888 | 878 | 878 | -57.2% | **257** | 541 | -52.5% |
| difference, 0 and as many | **516** | 1425 | 1418 | 1115 | 1115 | -53.7% | **437** | 1039 | -57.9% |
| intersection, 0 and as many | **538** | 1423 | 1416 | 1103 | 1103 | -51.2% | **437** | 1005 | -56.5% |
| union, 0 and as many | **571** | 1493 | 1486 | 1182 | 1182 | -51.6% | **451** | 1062 | -57.5% |
| isSorted, 10 | **1521** | 2250 | 2246 | 2074 | 2074 | -26.6% | **1443** | 1844 | -21.7% |
| isSortedAndUniquified, 10 | **1530** | 2108 | 2104 | 1981 | 1981 | -22.7% | **1452** | 1817 | -20.1% |
| searchSorted, 10 | **898** | 1964 | 1951 | 1742 | 1742 | -48.4% | **798** | 1534 | -48.0% |
| searchSorted, 10, not there | **1029** | 2096 | 2083 | 1869 | 1869 | -44.9% | **929** | 1661 | -44.1% |
| inSorted, 10 | **840** | 1973 | 1960 | 1641 | 1641 | -48.8% | **740** | 1499 | -50.6% |
| reverse, 10 | **1598** | 2852 | 2848 | 2825 | 2825 | -43.4% | **1499** | 2507 | -40.2% |
| uniquifySorted, 10 | **1835** | 3335 | 3331 | 3359 | 3359 | -44.9% | **1717** | 3022 | -43.2% |
| difference, 10 and as many | **3800** | 5409 | 5402 | 5303 | 5303 | -28.3% | **3721** | 5227 | -28.8% |
| intersection, 10 and as many | **3031** | 4774 | 4767 | 4516 | 4516 | -32.8% | **2930** | 4418 | -33.7% |
| union, 10 and as many | **4375** | 6521 | 6514 | 6246 | 6246 | -29.9% | **4255** | 6126 | -30.5% |
| isSorted, 32 | **4293** | 5684 | 5680 | 5266 | 5266 | -18.4% | **4215** | 5036 | -16.3% |
| isSortedAndUniquified, 32 | **4324** | 5168 | 5164 | 5107 | 5107 | -15.3% | **4246** | 4943 | -14.1% |
| searchSorted, 32 | **1280** | 3768 | 3755 | 3512 | 3512 | -63.5% | **1180** | 3304 | -64.3% |
| searchSorted, 32, not there | **1411** | 3900 | 3887 | 3639 | 3639 | -61.2% | **1311** | 3431 | -61.8% |
| inSorted, 32 | **1204** | 3777 | 3764 | 3411 | 3411 | -64.7% | **1104** | 3269 | -66.2% |
| reverse, 32 | **4306** | 7139 | 7135 | 7090 | 7090 | -39.2% | **4207** | 6772 | -37.9% |
| uniquifySorted, 32 | **5049** | 8777 | 8773 | 8867 | 8867 | -42.4% | **4931** | 8530 | -42.2% |
| difference, 32 and as many | **10976** | 14227 | 14220 | 14560 | 14560 | -22.8% | **10897** | 14078 | -22.6% |
| intersection, 32 and as many | **8670** | 12373 | 12366 | 12244 | 12244 | -29.1% | **8569** | 12146 | -29.5% |
| union, 32 and as many | **12637** | 17660 | 17653 | 17446 | 17446 | -27.5% | **12517** | 17326 | -27.8% |

The methods that sort, look for equal elements and copy. "In no order" are hashes
of 0, 1, 2 and so on, and no element is there twice:

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| sort, 0 | **393** | 865 | 861 | 860 | 860 | -54.3% | **293** | 564 | -48.0% |
| sort, 2, in order | **639** | 1429 | 1425 | 1497 | 1497 | -55.1% | **539** | 1201 | -55.1% |
| sort, 2, reversed | **723** | 1463 | 1459 | 1539 | 1539 | -50.4% | **623** | 1243 | -49.9% |
| sort, 2, in no order | **639** | 1429 | 1425 | 1497 | 1497 | -55.1% | **539** | 1201 | -55.1% |
| sort, 10, in order | **1623** | 2982 | 2978 | 3096 | 3096 | -45.5% | **1523** | 2800 | -45.6% |
| sort, 10, reversed | 8011 | 3416 | **3412** | 3568 | 3568 | +134.7% | 7911 | **3250** | +143.4% |
| sort, 10, in no order | 4426 | 4373 | **4368** | 4884 | 4884 | +1.3% | 4326 | **4206** | +2.9% |
| sort, 32, in order | **4377** | 7544 | 7540 | 7856 | 7856 | -41.9% | **4277** | 7378 | -42.0% |
| sort, 32, reversed | 42396 | 8792 | **8788** | 9153 | 9153 | +382.4% | 42296 | **8626** | +390.3% |
| sort, 32, in no order | 45053 | 15727 | **15722** | 17408 | 17408 | +186.5% | 44953 | **15560** | +188.9% |
| sort, 100, in order | **12623** | 21694 | 21690 | 22618 | 22618 | -41.8% | **12523** | 21528 | -41.8% |
| sort, 100, reversed | 164048 | 25458 | **25454** | 26465 | 26465 | +544.4% | 163948 | **25292** | +548.2% |
| sort, 100, in no order | 189531 | 54482 | **54477** | 59399 | 59399 | +247.9% | 189431 | **54315** | +248.8% |
| sort, 1,000, in order | **123463** | 215778 | 215774 | 224802 | 224802 | -42.7% | **123363** | 215612 | -42.8% |
| sort, 1,000, reversed | 2433065 | 252842 | **252838** | 262399 | 262399 | +862.3% | 2432965 | **252676** | +862.9% |
| sort, 1,000, in no order | 2954170 | 744589 | **744584** | 798984 | 798984 | +296.7% | 2954070 | **744422** | +296.8% |
| insertionSort, 0 | **387** | 930 | 925 | 778 | 778 | -50.2% | **268** | 592 | -54.7% |
| insertionSort, 2, in order | **633** | 1329 | 1324 | 1203 | 1203 | -47.3% | **514** | 1017 | -49.5% |
| insertionSort, 2, reversed | **717** | 1382 | 1377 | 1252 | 1252 | -42.7% | **598** | 1066 | -43.9% |
| insertionSort, 2, in no order | **633** | 1329 | 1324 | 1203 | 1203 | -47.3% | **514** | 1017 | -49.5% |
| insertionSort, 10, in order | **1617** | 3282 | 3277 | 3396 | 3396 | -50.6% | **1498** | 3092 | -51.6% |
| insertionSort, 10, reversed | 8005 | 5451 | **5446** | 5637 | 5637 | +46.9% | 7886 | **5261** | +49.9% |
| insertionSort, 10, in no order | 4420 | 4164 | **4159** | 4290 | 4290 | +6.2% | 4301 | **3974** | +8.2% |
| insertionSort, 32, in order | **4325** | 8658 | 8653 | 9432 | 9432 | -50.0% | **4206** | 8468 | -50.3% |
| insertionSort, 32, reversed | 78869 | 32156 | **32151** | 34201 | 34201 | +145.3% | 78750 | **31966** | +146.4% |
| insertionSort, 32, in no order | 46871 | 21704 | **21699** | 23104 | 23104 | +116.0% | 46752 | **21514** | +117.3% |
| insertionSort, 100, in order | **12707** | 25324 | 25319 | 28138 | 28138 | -49.8% | **12588** | 25134 | -49.9% |
| insertionSort, 100, reversed | 769155 | 258568 | **258563** | 275539 | 275539 | +197.4% | 769036 | **258378** | +197.6% |
| insertionSort, 100, in no order | 367213 | 133612 | **133607** | 142644 | 142644 | +174.8% | 367094 | **133422** | +175.1% |
| insertionSort, 1,000, in order | **125347** | 252708 | 252703 | 282522 | 282522 | -50.3% | **125228** | 252518 | -50.4% |
| insertionSort, 1,000, reversed | 76989395 | 23735202 | **23735197** | 25256523 | 25256523 | +224.3% | 76989276 | **23735012** | +224.4% |
| insertionSort, 1,000, in no order | 39253446 | 12195021 | **12195016** | 12979779 | 12979779 | +221.8% | 39253327 | **12194831** | +221.9% |
| hasDuplicate, 0 | **415** | 777 | 772 | 680 | 680 | -38.9% | **296** | 428 | -30.8% |
| hasDuplicate, 2 | **952** | 1414 | 1409 | 1374 | 1374 | -30.7% | **833** | 1122 | -25.8% |
| hasDuplicate, 10 | 3981 | 3188 | **3183** | 3332 | 3332 | +25.0% | 3862 | **2998** | +28.8% |
| hasDuplicate, 32 | 10330 | 7889 | **7884** | 8513 | 8513 | +31.0% | 10211 | **7699** | +32.6% |
| hasDuplicate, 100 | 35499 | 23604 | **23599** | 25780 | 25780 | +50.4% | 35380 | **23414** | +51.1% |
| hasDuplicate, 1,000 | 357641 | 245539 | **245534** | 268587 | 268587 | +45.6% | 357522 | **245349** | +45.7% |
| copy, 0 | **385** | 921 | 917 | 878 | 878 | -56.1% | **266** | 604 | -56.0% |
| copy, 2 | **397** | 1347 | 1343 | 1314 | 1314 | -69.7% | **278** | 1040 | -73.3% |
| copy, 10 | **445** | 3053 | 3049 | 3060 | 3060 | -85.4% | **326** | 2786 | -88.3% |
| copy, 32 | **579** | 7758 | 7754 | 7875 | 7875 | -92.5% | **460** | 7601 | -93.9% |
| copy, 100 | **1005** | 22406 | 22402 | 22863 | 22863 | -95.5% | **886** | 22284 | -96.0% |
| copy, 1,000 | **8345** | 231593 | 231589 | 236550 | 236550 | -96.3% | **8226** | 231471 | -96.4% |

### Base64

The number is that of the input bytes. The first six rows take just the
bytes, the seventh a flag as well and the next two both flags. The last
two decode the encodings of 32 and 1,024 bytes.

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| encode, 0 | **411** | 952 | 933 | 669 | 669 | -38.5% | **360** | 593 | -39.3% |
| encode, 1 | **887** | 1435 | 1336 | 1061 | 1061 | -16.3% | **836** | 985 | -15.1% |
| encode, 2 | **887** | 1435 | 1336 | 1061 | 1061 | -16.3% | **836** | 985 | -15.1% |
| encode, 3 | **887** | 1435 | 1336 | 1061 | 1061 | -16.3% | **836** | 985 | -15.1% |
| encode, 32 | 5222 | 3130 | 2935 | **2710** | **2710** | +92.6% | 5171 | **2634** | +96.3% |
| encode, 1024 | 148911 | 60127 | **56154** | 57584 | 57584 | +165.1% | 148860 | **56058** | +165.5% |
| encode, 32, file safe | 5495 | 3260 | 3065 | **2847** | **2847** | +93.0% | 5422 | **2727** | +98.8% |
| encode, 32, no padding | 5848 | 3334 | 3139 | **2925** | **2925** | +99.9% | 5753 | **2786** | +106.5% |
| encode, 32, file safe, no padding | 5848 | 3334 | 3139 | **2925** | **2925** | +99.9% | 5753 | **2786** | +106.5% |
| decode, 0 | **550** | 879 | 863 | 657 | 657 | -16.2% | **436** | 559 | -22.0% |
| decode, 4, two pads | **1071** | 1351 | 1257 | 1092 | 1092 | -1.9% | **957** | 994 | -3.7% |
| decode, 4, one pad | **1071** | 1351 | 1257 | 1092 | 1092 | -1.9% | **957** | 994 | -3.7% |
| decode, 4 | **1071** | 1351 | 1257 | 1092 | 1092 | -1.9% | **957** | 994 | -3.7% |
| decode, 3, file safe | 1071 | 1305 | 1210 | **1040** | **1040** | +2.9% | 957 | **942** | +1.6% |
| decode, 44 | 5989 | 2940 | 2846 | **2761** | **2761** | +116.9% | 5875 | **2663** | +120.6% |
| decode, 1368 | 169700 | 58145 | **55695** | 58258 | 58258 | +204.6% | 169586 | **55577** | +205.1% |

### For each level and each turn

The difference of two rows, so without the entry, the arguments and the return:

| Gas | Tarn | upstream | osaka | ir |
| --- | ---: | ---: | ---: | ---: |
| `verify`, one more level (10 to 32) | **151.8** | 215.1 | 214.1 | 195.1 |
| `verifyCalldata`, one more level (10 to 32) | 151.8 | 122.0 | **121.0** | 124.0 |
| `rpow`, one more squaring (exponent 256 to 512) | 162 | 147 | 147 | **131** |
| `rpow`, one more squaring and product (255 to 511) | 239 | 231 | 231 | **228** |

ir-clz is the same as ir here.

### Where Tarn loses

- For exponents 255 to 512 in the table, `rpow` costs 2.9% to 14.3% more
  as called. Without the entry it costs 10 gas less at 255, one more at 511
  and 10.1% to 11.3% more at 256 and 512. The loop tests at the foot of
  each turn. Compared with ir, a squaring alone costs 31 gas more and a
  squaring with a product costs 11 gas more.
- `verifyCalldata` from 3 levels on as called, +1.7% at 3 and +19.0% at 32, and
  in every row with the method alone. Of a call 23 gas are the test that the
  proof has fewer than 2^64 words. A level takes 30.8 gas more than in
  the best build. The compiler keeps the index and multiplies it anew in each
  turn, tests the end at the head of the loop and hashes a pair behind a
  branch. The original counts a pointer up, tests at the foot and finds the
  place of each word by arithmetic.
- For unordered arrays of 10 or more elements in the table, `sort` costs 1.3%
  to 862.3% more and `insertionSort` costs 6.2% to 224.3% more. Moving an
  element up one place in `insertionSort` costs about 154 gas in Tarn and 47
  in the original, comparing 1,000 elements in order and in reverse order.
  For each move Tarn tests both indexes against the size, computes both
  places from their indexes, and counts the turns beside the place. The original
  moves one pointer. `sort` also has another algorithm: the original is a quicksort
  that finds an array in reverse order first, and Tarn's is a Shell sort, which moves
  elements more often in a long array. A quicksort needs a stack of the parts that
  are left and a merge sort a second array, and a method has one array.
- At two elements `hasDuplicate` costs 952 gas against 1,374. From 10
  elements on it costs 25.0% to 50.4% more. From 100 to 1,000 each extra
  element costs 357.94 gas in Tarn and 246.59 in the original. Tarn clears
  the table with one CODECOPY and tests each slot against the size. The
  original clears the table with one CALLDATACOPY.
- Base64 takes 148,911 gas to encode 1,024 bytes and 169,700 to decode
  the result. Osaka takes 56,154 and 55,695. Each character costs two
  lookups by BYTE to encode and three to decode. The original has one
  MLOAD for each. Tarn also keeps a partial word and tests at each turn
  whether it has a whole one to write.
- By the entry alone, `popCount` (+1.2% as called), `sqrt` (+22.6%), `lnWad`
  where it reverts (+13.2%) and `expWad` that is too large (+2.3%). By itself each
  takes less: -16.5%, -10.7%, -22.0% and -29.0%.

The entry of FixedPointMathLib asks for its 10 methods one after another in the
order of the source, 22 gas each, so `sqrt` is found last, for 228 gas. The best
build finds it for 120. This is what the compiler chooses at 1,000 runs: by its
model a search by halves would save 37 gas of the mean call and cost 29 bytes
more, which at 1,530 gas a byte is 44 gas a call. From 11 methods on it takes the
halves. Over the ten methods the entry takes 132 gas on the mean, and 150 to 175
in the original's builds. Neither the order nor the runs were set to better these
rows.

### What a gain is not

- `verify` takes its proof in memory in the original, and solc copies it there
  first. Tarn's reads the calldata, since only calldata that no
  encoder writes [shows the difference](#what-is-checked-by-running), and is the
  same function as its `verifyCalldata`. So the 24% to 38% is mostly that
  copy. `verifyCalldata` is the row that compares the two loops.
- `reverseBytes` and `reverseBits` hide their first mask from solc behind
  `x == 0` in the original, which saves about 200 bytes and costs gas. The Lean
  has the mask as a constant.
- `fullMulDiv` that is too large reverts before it finds the remainder and the
  power of 2 in `d`. The original finds both first.
- The arrays of LibSort, that of `hash(bytes32[])` and the bytes of `recover`,
  `tryRecover`, `canonicalHash`, `hash`, `eq` and `toEthSignedMessageHash` are
  in memory in the original, and solc copies them there first. Tarn's reads the
  calldata. For an array that copy is most of the gain: `hash(bytes32[])` takes
  74 to 96 gas for each element more in the original, and hashing it is 6 of
  these. So the loops by themselves, over arrays that already are in memory, are
  likely lower in the original. One more element in both arrays of `difference`
  (10 to 32) takes 326 gas in Tarn and 401 in osaka, which with two copies of up
  to 90 would leave about 220. That is an estimate: no build without the copy
  was measured. The rows that end in `Calldata` compare without one.
- `copy` is one CALLDATACOPY and a RETURN. The original gets its array in memory
  from solc and copies it there once more, so the row compares two contracts and not
  two ways to copy. `sort` of an array in order reads it once and returns it, and
  there too the copy of solc is a part of the gain.
- `reverse`, `uniquifySorted`, `sort` and `insertionSort` change the array in place
  in the original. Here they return a new one, and so does the Solidity beside it.
- The two compilers choose the order of their tables apart. The columns with the
  method alone leave that out.

No inlined form (`verbatim`) is measured here. It would have a table of its own,
since that path has only a check in Rust and no theorem.

### Size and deployment

| Runtime bytes | Tarn | upstream | osaka | ir | ir-clz | Against the smallest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| FixedPointMathLib | 2,069 | 2,319 | 2,065 | 2,058 | **1,847** | +12.0% |
| LibBit | **943** | 2,100 | 1,258 | 1,857 | 1,338 | -25.0% |
| MerkleProofLib | **347** | 686 | 662 | 496 | 496 | -30.0% |
| DateTimeLib | **783** | 1,204 | 1,177 | 865 | 865 | -9.5% |
| ECDSA | 3,078 | 2,966 | 2,854 | **2,383** | **2,383** | +29.2% |
| EfficientHashLib | **2,422** | 3,782, less two | 3,662, less two | 2,594 | 2,594 | -6.6% |
| LibSort | 3,913 | 2,788 | **2,749** | 2,947 | 2,947 | +42.3% |
| Base64 | 2,309 | 1,407 | **1,348** | 1,741 | 1,741 | +71.3% |

What the bytes cost under Glamsterdam at 1,530 gas each. This is computed from
the sizes and not measured, and is without the rest of a creation:

| Gas for the code | Tarn | Smallest build of the original | Difference |
| --- | ---: | ---: | ---: |
| FixedPointMathLib | 3,165,570 | **2,825,910** | +339,660 |
| LibBit | **1,442,790** | 1,924,740 | -481,950 |
| MerkleProofLib | **530,910** | 758,880 | -227,970 |
| DateTimeLib | **1,197,990** | 1,323,450 | -125,460 |
| ECDSA | 4,709,340 | **3,645,990** | +1,063,350 |
| EfficientHashLib | **3,705,660** | 3,968,820 | -263,160 |
| LibSort | 5,986,890 | **4,205,970** | +1,780,920 |
| Base64 | 3,532,770 | **2,062,440** | +1,470,330 |

FixedPointMathLib is larger than three of the four builds. ECDSA, LibSort and
Base64 are larger than all of them. All of Tarn's are builds for gas.
A build with `opt = "size"` was not measured.

The figures are of these codes, which `make check` compares with what it built:

| Code | SHA-256 of `out/Witness.hex` |
| --- | --- |
| fixed-point | `aab38d328e3feb20bcd5a6be25982b630fac18c4aa527cd04b2fc2fb19c0f3e8` |
| bit | `7126a5decb18c712764870408960e524099b9edc654f160a949585d5d48e52ea` |
| merkle | `0f65537f27cba0f705637db8f9a36b54754588194fe53ccb04a3c741ba952280` |
| date-time | `104e527207e56101fc82a7fc6ab1286e93993383155fb93be5d2e27288c33fec` |
| ecdsa | `829e4966b04f2212c429e3ca301f82fddf427e27db562f7525079fde5be7f4b8` |
| hash | `f599fbb6c9e5fdae4cacf3c92f63026ae1c7b6393a53ce60c95709944c993a0e` |
| sort | `d0511e4c83f38f3d6ca5e1a7fc27569849db594c850098ae4cdbfed50bd2bcd3` |
| base64 | `962deb5a3cd0f8715aaa58d5988ff51af6a2f3905ec2691376009149d9d4d399` |
| sha2, of `.tarn/out/sha2.hex` | `9777e60b03b837ce03c2e26f2bcb60e4a7be3b8cd663eaa74b7b7fe20df121e0` |

## What is checked by running

`make compare` sends the same calldata to Tarn's proved bytes and to all four
builds of the original, and asks for the same end and the same bytes, revert
data included:

- 27 fuzz tests of 5,000 runs each with a fixed seed, over all 85 methods.
  They also cut words to random sizes, since random words alone are nearly all
  of 250 bits, and take products next to 2^256, quotients that fit by one,
  squares with their neighbours, real dates, and proofs with one bit
  or more of the root, the leaf or a sibling changed.
- Chosen edges: 18 words in every place of the products, the quotients and
  `rpow`, every bit by itself, both ends of `expWad`, the end of February in
  each year from 1599 to 2401, and proofs of words that are equal, 0 or the
  largest.
- For ECDSA signatures that hold, in every form and with `N - s`, the same with
  bits changed, words at the ends of the order and of the field, every length of
  a signature up to 100, and messages on both sides of each length with one more
  digit.
- For LibSort all arrays of up to four of the words 0, 1, 2 and the last one,
  also in no order, and fuzzed arrays of up to 23 words, in order and not. For
  the sorts, `hasDuplicate` and `copy` these have up to 59 words, and each length up
  to 69 is run in order, reversed, in no order and with equal elements, since
  `sort` takes another way from 25 on.
- For Base64 the vectors of RFC 4648, every length from 0 to 100 and one of
  4,097 bytes, both alphabets with and without padding, and the comma of RFC
  3501. Each encoding is decoded again. The decoder also gets mixed alphabets,
  short tails and misplaced equals signs.
- For 32 of the methods, calldata of every length from none to all of it, with
  bytes after the arguments, and a call with value.
- Each custom error by its selector: `MulWadFailed`, `DivWadFailed`,
  `FullMulDivFailed`, `ExpOverflow`, `LnWadUndefined` and `RPowOverflow`.

The `uint8` of `recover`, `tryRecover` and `canonicalHash` reverts above 255 in
both, and the flags of `encode` above 1. Words that are no date or no month
have the same answers as in the original.

Three differences are in what no encoder writes, for arrays and for bytes. The
tests `testFuzz_encoding` hold Tarn to this and to the same answer everywhere
else:

| Calldata | The original from solc | Tarn |
| --- | --- | --- |
| The offset of the array is no multiple of 32, or points into the three words before it | takes it where the array lies in the calldata | reverts with no data |
| The zeros that fill `bytes` up to whole words are cut off | takes it | reverts with no data |
| An array or `bytes` that the original has in memory, with a length that is too large for it | reverts with Panic(0x41) | reverts with no data |

The first two are Tarn's ABI decoder, as [the user
guide](../../docs/user-guide.md) says. The reader of `decode(string)` is in
Main.lean itself and takes unaligned offsets and a string without the zeros
after it, as solc does.

A character outside both alphabets and the comma can decode to other bits than
in the original, which promises nothing for one: `[` counts as 63 there and as
0 in Tarn.

Two more are in the functions of ECDSA:

| Case | The original from solc | Tarn |
| --- | --- | --- |
| `toEthSignedMessageHash` of 1,000,000 bytes or more | spends all gas | reverts with no data |
| The call of ecrecover fails, which on a real chain is only for want of gas | `InvalidSignature` in `recover`, and 0 in `tryRecover` | reverts with no data |

The second is the model's: a closed call of a precompile that fails has to
revert. No test reaches it.

## What is proved

`tarn build` proves for each contract, with axioms `[propext, Quot.sound]`
alone:

- `Verified.bytecode`: the runtime computes `dispatch` of Main.lean, for every
  call.
- `Verified.encodedCall`: calldata as Solidity encodes it reaches the method
  with those arguments. The table leaves the string of `decode` to the
  method itself. Its theorem below starts at the selector.

Spec.lean of each says what the bytes return when they are called with
Solidity's encoding of the arguments and no value. All of it has the same two
axioms, and the storage stays as it was:

| Theorem | Says |
| --- | --- |
| `mulWad`, `mulWadUp` | `x * y / 10^18` rounded down or up if `x * y` is below 2^256. If not, `MulWadFailed` |
| `divWad`, `divWadUp` | `x * 10^18 / y` rounded down or up if `y` is not 0 and `x * 10^18` is below 2^256. If not, `DivWadFailed` |
| `fullMulDiv`, `fullMulDivUp` | `x * y / d` of the whole product, rounded down or up, if `d` is not 0 and that is below 2^256. If not, `FullMulDivFailed` |
| `sqrt` | An `r` with `r^2 <= x < (r + 1)^2`, for every word |
| `fls`, `clz`, `ffs` | The highest bit, the zeros above it and the lowest bit, and 256 for the word 0 |
| `popCount`, `isPo2` | How many bits are set, and 1 for the powers of 2 alone |
| `commonBitPrefix` | `x` cut below the lowest place from which on the two words agree |
| `Merkle.runtime` | For a proof of fewer than 2^64 words both methods return 1 if the hash, folded from the leaf over the words of the calldata where the decoder finds the proof, ends at the root, and else 0. Each pair is hashed with the lower word first. That these words are the elements of the encoded array is `Canonical.layout` of the library, and is not said again here |
| `date_round_trip` | `timestampToDate` gives back the date of `dateToTimestamp`, at any second of its day |
| `time_round_trip` | Each time up to the last one of the range has a date, and that gives the start of its day |
| `isLeapYear`, `daysInMonth`, `weekday` | The Gregorian rule, the days of a month or 0, and 1 for Monday to 7 for Sunday |
| `recover_bytes`, `recover_short`, `recover_parts` | `recover` asks ecrecover for the `v`, `r` and `s` that the caller's signature has, for 65 bytes, 64 bytes or words, and returns the address of the answer. `InvalidSignature` for the answer 0 and for bytes of another length |
| `tryRecover_*` | The same with 0 for the error |
| `short_is_long` | The 64 bytes of ERC-2098 are the same signature as its 65 bytes |
| `message`, `message_hash` | The hash of the prefix of EIP-191, the length in decimal digits and the message, below a million bytes. A longer one reverts |
| `canonical_bytes`, `canonical_short`, `canonical_parts` | The hash of `r`, the lower `s` and its `v`. With `canonical_same` both signatures of a message with `s` and `N - s` have one hash |
| `hash_words`, `hash_array`, `hash_bytes`, `hash_part`, `hash_from` | The hash of exactly the given words or bytes, or of those from `start` up to `end`, both cut to the length |
| `eq_iff` | 1 if the bytes are the 32 of the word, and else 0 |
| `isSorted_iff`, `isSortedAndUniquified_iff` | 1 if no element is below one before it, or if each is above all before it, for any array |
| `searchSorted_finds`, `inSorted_iff` | For an array in order: whether the element is there, and an index of it, or that of the last element below it, or 0 |
| `insertionSort_sorts`, `sort_sorts` | For any array: the same elements, each as often, in ascending order |
| `hasDuplicate_iff` | 1 if an element is there twice, and else 0, for any array |
| `copy_runs` | The array itself |
| `reverse_runs` | The elements from the last to the first |
| `uniquifySorted_runs` | For an array in order: a strictly ascending array of the same elements |
| `difference_runs`, `intersection_runs`, `union_runs` | For two strictly ascending arrays: a strictly ascending array of what is in the first alone, in both, or in one of them |
| `Base64.runtime_encode` | The bytes of RFC 4648, with `+` and `/` or `-` and `_`. The length is four times the number of groups of up to three bytes, or `(4*n+2)/3` rounded down without padding |
| `Base64.runtime_decode` | Three bytes from each four characters of either alphabet, also with `,` for 63. Each of the last two positions that holds `=` removes a byte for whole groups. A short group of two or three gives one or two bytes |
| `Base64.runtime_round_trip` | A second call that gives the string of the first to `decode` returns the original bytes in all four modes |
| `isSupportedDate` | 1 for the dates from 1970 to the end of year 2^32 - 1, and 0 for all other words |

[DateProof.lean](date-time/formal/DateProof.lean) says of the source that the
numbers of the days are those of the calendar: 1970-01-01 is 0 and the date
after another has the next number.

For ECDSA, EfficientHashLib, LibSort and the three forms of `encode` the
theorems use [Given.lean](hash/formal/Given.lean) to recover the bytes and
words that the caller gives. They take `Canonical`, that
the arguments have an encoding of less than 2^256 bytes, and an array or bytes
of a length below 2^64, of both arrays together in a merge, of `bytes32[]`
to hash and an array to `copy` below 2^59, and of one for `hasDuplicate` below
2^63. For arrays in no order the source theorems `*_exact` say which function
of [Sets.lean](sort/formal/Sets.lean) runs.

For `decode(string)` the offset and length are below 2^64 and the string
fits in the calldata. [Alphabet.lean](base64/formal/Alphabet.lean) checks
all 64 digits of both alphabets and the inverse table on every byte.
[Decoding.lean](base64/formal/Decoding.lean) proves
`plain (text bs safe bare) = bs` for every list of bytes, without a length
bound. The original leaves the answer on invalid text undefined. The
theorem gives Tarn's answer there too.

What this does not cover:

- How close `expWad` and `lnWad` are to the real functions. What is proved is
  where they revert, that they return elsewhere and that `expWad` is 0 for small
  arguments, all in the source and not of the bytes.
- What `rpow`, `countZeroBytes`, `reverseBits`, `reverseBytes`,
  `commonNibblePrefix` and `commonBytePrefix` compute. For these there is the
  theorem that the bytes do what the source does, and the tests above.
- `dateToEpochDay` in the bytes, which DateProof.lean has in the source, and
  `epochDayToDate` by itself: `timestampToDate` is the same function of a day.
- Whether an address signed anything. The answer of ecrecover is a parameter of
  the model, as the hash is. `canonicalHash` of `r` and `vs` leaves an `s` in
  the upper half as it is, as the original does.
- That these are Solady's functions. No theorem mentions its Solidity: that is
  tested.
- Keccak-256. The hash is a parameter of the model, and nothing is said of
  collisions or of trees whose inner nodes pass as leaves.
- Except for `decode`, the theorems of Spec.lean are about calldata as
  Solidity encodes it. Of any other `Verified.bytecode` says that the bytes
  do what the source does.
- Gas is outside the model. So nothing is proved of how many steps a sort or the
  search in the table of `hasDuplicate` takes, and no bound for the worst array.
  Elements whose hashes end in one slot make `hasDuplicate` quadratic, as they do in
  the original.

## sha2

`sha2(bytes32)`, `sha2(bytes)`, `sha2(bytes,uint256)` and `sha2(bytes,uint256,uint256)`: the
SHA2-256 of a word, of all bytes, of those from `start` on and of those from `start` up to
`end`, by the precompile at address 2. It is a project without storage, so its audit has the
29 pins of such a one and none of the stateful library.

The original has the last three twice, for bytes in memory and in the calldata. The
calldata of a call is all that a contract has, so here is one of each. **Beside the
original that reads the calldata Tarn is higher in all seven rows**, by 3 to 126 gas:

| Osaka | Tarn | upstream | osaka | ir | Against the lowest |
| --- | ---: | ---: | ---: | ---: | ---: |
| sha2(bytes32) | 372 | 517 | 511 | 369 | +0.8% |
| sha2(bytes), none | 669 | 782 | 775 | 577 | +15.9% |
| sha2(bytes), 3 bytes | 687 | 797 | 790 | 592 | +16.0% |
| sha2(bytes), 256 bytes | 813 | 923 | 916 | 718 | +13.2% |
| sha2(bytes,uint256), 100 of 256 bytes | 825 | 969 | 961 | 732 | +12.7% |
| sha2(bytes,uint256,uint256), 100 of 256 bytes | 848 | 981 | 972 | 726 | +16.8% |
| sha2(bytes,uint256,uint256), an empty part | 783 | 912 | 903 | 657 | +19.2% |

Beside the one that reads the memory, where solc copies the bytes first, it is lower in
six of the seven:

| Osaka | Tarn | upstream | osaka | ir | Against the lowest |
| --- | ---: | ---: | ---: | ---: | ---: |
| sha2(bytes32) | 372 | 517 | 511 | 369 | +0.8% |
| sha2(bytes), none | **669** | 887 | 881 | 706 | -5.2% |
| sha2(bytes), 3 bytes | **687** | 905 | 899 | 724 | -5.1% |
| sha2(bytes), 256 bytes | **813** | 1031 | 1025 | 850 | -4.4% |
| sha2(bytes,uint256), 100 of 256 bytes | **825** | 1098 | 1091 | 885 | -6.8% |
| sha2(bytes,uint256,uint256), 100 of 256 bytes | **848** | 1110 | 1102 | 882 | -3.9% |
| sha2(bytes,uint256,uint256), an empty part | **783** | 1062 | 1054 | 834 | -6.1% |

ir-clz is the same as ir. There is no column for the method alone, since the entry here
does a part of the methods' work before it finds one. The runtime has 644 bytes, and the
builds of the original that reads the calldata have 746, 716 and 479, so it is 34.4%
larger than the smallest.
Tarn asks for the padding of `bytes` too, which solc does not, and each method has its own
call of the precompile. How much of the difference each of these is was not measured.

`Spec.lean` in [sha2/spec](sha2/spec/Spec.lean) has four theorems, all about the deployed
bytes (`Tarn.EVM.Runs`) with the axioms `[propext, Quot.sound]`:

| Theorem | Says |
| --- | --- |
| `sha2_word`, `sha2_all` | The word that the precompile answers for exactly the 32 bytes of the word, or for all the bytes |
| `sha2_from`, `sha2_part` | The same for the bytes from `start` on, or up to `end`, both cut to the length, and for none where `end` is no higher than `start` |

They are about calldata as Solidity encodes it, with less than 2^64 bytes in the last two.
What the precompile answers is a parameter of the model. So nothing is proved of SHA2-256
itself: seven answers of FIPS 180-4 and of `shasum` are in [Tarn.toml](sha2/Tarn.toml), and
the tests compare with `sha256` of Solidity. Where the precompile fails, which on a real
chain is only for want of gas, this reverts with no data and the original ends with
INVALID.

6 tests, 3 of them of 5,000 runs: the word, bytes of up to 255 with any part of them,
every length around a block of 64 bytes, calldata cut off anywhere, and offsets and
lengths that no encoder writes. In the last Tarn may refuse what solc takes and never
gives another answer.

Two things that Tarn does not do yet showed here:

- One call of the precompile that all methods share is placed where their ways
  part. With all seven methods of the original in one table a call of one ran
  the calls of others too, so the ones for memory and calldata are not both here.
- `bytes` without their padding are refused, as [above](#what-is-checked-by-running).

## Time and memory

One process at a time, with `LEAN_NUM_THREADS=1`, on an Apple Silicon Mac with
other work on it. The memory is the peak of the largest process and that of all
together.

| Contract | `make check` of it alone | Peak memory | `make audit` of it alone, with two fresh replays | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| fixed-point | 115 s | 1,848 / 1,920 MB | 471 s | 2,124 / 2,185 MB |
| bit | 52 s | 2,161 / 2,224 MB | 250 s | 2,286 / 2,333 MB |
| merkle | 28 s | 1,826 / 1,879 MB | 308 s | 2,052 / 2,112 MB |
| date-time | 53 s | 2,501 / 2,554 MB | 256 s | 2,583 / 2,659 MB |
| ecdsa | 63 s | 1,963 / 2,050 MB | 502 s | 2,211 / 2,272 MB |
| hash | 72 s | 1,968 / 2,061 MB | 424 s | 2,219 / 2,283 MB |
| sort | 450 s | 2,273 / 2,369 MB | 1,399 s | 2,315 / 2,387 MB |
| sha2 | 95 s | 1,834 / 1,938 MB | 191 s | 2,512 / 2,730 MB |

The audits of bit and date-time were taken on an earlier version of the library.
Their code is the same to the byte. The times for sort and Base64 are from before
the compiler simplified the words and tests of an open buffer. Most of the time
of sort is the search of the optimizer, and its audit is without the build.

For Base64 the times were taken after the search at 1,000 runs.
`tarn build --proof-only` took 89 s and `lake build +Spec` another 8 s,
with peaks of 2,692 / 2,741 MB. The audit with both replays, apart from the
build, took 631 s and 2,728 / 2,785 MB.

## How the source differs from the Solidity

The steps, the constants and the rounding are the original's. These differ:

- `rpow` is a `for` of 256 turns that stops when the exponent is 0, since the
  language has no `while`. The exponent has 256 bits, so nothing is cut off.
- `verify` reads the calldata.
- `fullMulDiv` tests the quotient first, and the first mask of `reverseBytes` is
  a constant, as [above](#what-a-gain-is-not).
- `recover`, `hash`, `eq` and the methods of LibSort read the calldata, and
  `reverse`, `uniquifySorted`, `sort` and `insertionSort` return a new array.
- `sort` is an insertion sort up to 24 elements and a Shell sort above, where each
  gap is a third of the one before, down to 1. The original is a quicksort.
  `insertionSort` puts each element in its place as it reads it, where the original
  has the array in memory.
- The table of `hasDuplicate` has `2 * n + 1` slots with an index and 1 in each, and
  the original one of a power of 2 with pointers. The hash is the same.
- Base64 reads the calldata, looks up characters with BYTE and collects the
  answer a word at a time. The original has its tables in memory and writes
  four or three bytes at a time.
- `search` is a `for` of 256 turns and `union`, `difference` and `intersection`
  one of as many turns as both arrays have elements, for want of a `while`. The
  original of `union` copies the rest of one array after its loop.
- The decimal digits of a length are a branch for each number of digits. The
  original has a loop.
- The table of `sort` lists its methods in another order than LibSort.sol has
  them, and so does the Solidity beside it. The 13 are found by halves of their
  selectors, for 78 to 120 gas.
- `hash` of a part cuts `end` to the length by a branch. The original has a
  formula without one, which Tarn [refuses](#what-tarn-cannot-do-yet).
- `Words.lean` names the operations on words, `add` or `shl`, since the source
  is a formula of the EVM as the original's assembly is.

### What is there for the compiler

| What | Where | Why |
| --- | --- | --- |
| Each operation of Words.lean is in `tx_inline` | [Words.lean](fixed-point/formal/Words.lean) | The reader takes no operators on words that a project defines. Without the attribute it says "cannot read the number 2^256", which does not name the cause |
| `decode` tests the number of groups against 2^64 before its loop | [base64](base64/formal/Main.lean) | The build asks for a bound of the bytes that a loop writes. It finds none here, since the count comes from a difference, the size less the padding, which it does not know to stay above 0. The test cannot fail, since the length is below 2^64 |
| `encode` does the same | [base64](base64/formal/Main.lean) | The build finds the bound of this count by itself. Without the test the first two forms take 23 gas less, but the third has its stack in another order and takes 13 gas more for each 24 bytes, 500 more for 960 bytes |
| `decode(string)` reads the offset and length itself | [base64](base64/formal/Main.lean) | The table takes `bytes` but has no argument `string`. The layout is the same and the selector differs |
| Words.lean, Encoded.lean and Given.lean are copies in several projects | [Makefile](Makefile) | A project reads only its own directory. `make copies` compares them |

### What Tarn cannot do yet

Met on the way and left as it is, with no change of the compiler:

1. A loop whose count is computed from a value that the loop also carries, with
   a branch in its turn, stops with "no head state at PC". That was `rpow` with
   `256 - clz(y)` turns.
2. Loops over calldata have no counted pointer and no test at the foot, and the
   pair of a Merkle tree is hashed behind a branch. These are what
   `verifyCalldata` loses.
3. `verifyMultiProof` and `verifyMultiProofCalldata` are not here. They take
   `bool[]`, which the decoder has no form for ("unsupported Tx argument
   bool[]"), and need a queue in memory that a loop carries ("a loop carries
   U256, Address, Bool, Bytes32 and signed values, not Array Nat").
4. `let` in a pure helper is copied to each use, so a helper that names a value
   has to be in `Tx`.
5. There is no `while`.
6. A length that is a formula of other values, such as `(first < end) * (end -
   first)`, can be refused where bytes are hashed. The bound of 2^64 is then
   known for one of two equal nodes and asked of the other ("invalid certificate
   for Witness").
7. Offsets of arrays that solc takes and Tarn refuses, as in
   [the table above](#what-is-checked-by-running).
8. The compiler tests the index at each read and write of the table in
   `hasDuplicate`, as [above](#where-tarn-loses).
9. The stack is arranged for a contract as a whole, so one method can cost another
   gas. When the compiler began to simplify the words of an open buffer,
   `searchSorted` of 10 elements went from 887 gas to 898, though it opens
   no buffer.

## Reproduce

From the root run `make build lean` once, then here:

```sh
make check      # Builds, theorems and Spec.lean of all fifteen. No network
make fetch      # The libraries of Solady, compared with the hashes here
make reference  # The four builds of the original, and their sizes
make compare    # Tarn beside them: edges, fuzzed inputs and the gas tables
make entry      # The gas of each entry up to the jump to a method
make audit      # `tarn audit`, the main claims and a fresh replay of the proofs
```

`make reference` needs solc 0.8.34 and 0.8.36 where svm puts them, or
`SOLC=<path>` and `SOLC36=<path>`.

## License and attribution

No source or test of the original is in this repository. `make fetch` downloads
the 18 files of [upstream.sha256](reference/upstream.sha256), compares each and
puts it where git ignores it. The contracts of [reference/src](reference/src)
are ours and call the original's libraries or inherit its contracts.

The proof that `fullMulDiv` is exact has its number theory from
[FullMathProof.lean](../uniswap-v3/formal/FullMathProof.lean) of this
repository, which is under MIT. Whom the original credits is in
[LICENSE](LICENSE).
