# Four libraries of Solady beside the original

`FixedPointMathLib`, `LibBit`, `MerkleProofLib` and `DateTimeLib` of
[Solady](https://github.com/Vectorized/solady) in Lean, as four contracts. Each
function of the original's library is one external method, and a Solidity
contract with the same methods over the original's libraries stands beside it.
The licence is MIT, that of the original: see [LICENSE](LICENSE).

The original is pinned at `213c210e269b143b8e5728ac823aa71dbad2719d`.

| Contract | Functions | Claims about the bytes |
| --- | --- | --- |
| [fixed-point](fixed-point/formal/Main.lean) | `mulWad`, `mulWadUp`, `divWad`, `divWadUp`, `fullMulDiv`, `fullMulDivUp`, `sqrt`, `expWad`, `lnWad`, `rpow` | [Spec.lean](fixed-point/formal/Spec.lean): the first seven are exact |
| [bit](bit/formal/Main.lean) | `fls`, `clz`, `ffs`, `popCount`, `countZeroBytes`, `isPo2`, `reverseBits`, `reverseBytes`, `commonBitPrefix`, `commonNibblePrefix`, `commonBytePrefix` | [Spec.lean](bit/formal/Spec.lean): six of the eleven |
| [merkle](merkle/formal/Main.lean) | `verify`, `verifyCalldata` | [Spec.lean](merkle/formal/Spec.lean): both |
| [date-time](date-time/formal/Main.lean) | `dateToEpochDay`, `epochDayToDate`, `dateToTimestamp`, `timestampToDate`, `isLeapYear`, `daysInMonth`, `weekday`, `isSupportedDate` | [Spec.lean](date-time/formal/Spec.lean): both round trips and the last four |

`rpow` is in FixedPointMathLib in the original too, not in LibBit. The other
functions of the four libraries, such as `cbrt`, `log2` or those of `bytes` in
memory, are not here.

## Four builds of the original

| Build | Compiler | Libraries |
| --- | --- | --- |
| upstream | solc 0.8.36 without the IR, for Paris: the profile `default` of Solady's foundry.toml | `src/utils` |
| osaka | solc 0.8.36 without the IR, for Osaka: its profile `post_osaka` | `src/utils/clz` where there is one |
| ir | solc 0.8.34 via IR, for Osaka | `src/utils` |
| ir-clz | solc 0.8.34 via IR, for Osaka | `src/utils/clz` where there is one |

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

Of the 31 methods Tarn is lower in every row of 25 as called, and of 29 with the
method alone. That is 44 and 48 of 59 rows. Four rows have the same gas as the
one above them, since the call takes the same path: `sqrt` of 256 bits, `expWad`
and `lnWad` below 1 and `rpow` with exponent 1. The rows Tarn loses are in the
tables and [below](#where-tarn-loses).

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
| fullMulDivUp, of 512 bits | **666** | 919 | 910 | 797 | 797 | -16.4% | **479** | 611 | -21.6% |
| sqrt | 445 | 617 | 487 | 484 | 363 | +22.6% | **217** | 243 | -10.7% |
| sqrt, of 256 bits | 445 | 617 | 487 | 484 | 363 | +22.6% | **217** | 243 | -10.7% |
| expWad | **493** | 726 | 721 | 528 | 528 | -6.6% | **372** | 452 | -17.7% |
| expWad, below 1 | **493** | 726 | 721 | 528 | 528 | -6.6% | **372** | 452 | -17.7% |
| expWad, 0 | **194** | 366 | 362 | 212 | 212 | -8.5% | **73** | 136 | -46.3% |
| expWad, too large, reverts | 219 | 323 | 318 | 214 | 214 | +2.3% | **98** | 138 | -29.0% |
| lnWad | 534 | 858 | 725 | 669 | 533 | +0.2% | **391** | 435 | -10.1% |
| lnWad, below 1 | 534 | 858 | 725 | 669 | 533 | +0.2% | **391** | 435 | -10.1% |
| lnWad of 0, reverts | 214 | 427 | 313 | 303 | 189 | +13.2% | **71** | 91 | -22.0% |
| rpow, exponent 0 | **374** | 536 | 531 | 394 | 394 | -5.1% | **165** | 252 | -34.5% |
| rpow, exponent 1 | **374** | 536 | 531 | 394 | 394 | -5.1% | **165** | 252 | -34.5% |
| rpow, exponent 255 | 2131 | 2153 | 2148 | 1990 | 1990 | +7.1% | 1922 | **1848** | +4.0% |
| rpow, exponent 256 | 1843 | 1796 | 1791 | 1539 | 1539 | +19.8% | 1634 | **1397** | +17.0% |
| rpow, exponent 511 | 2382 | 2384 | 2379 | 2218 | 2218 | +7.4% | 2173 | **2076** | +4.7% |
| rpow, exponent 512 | 2017 | 1943 | 1938 | 1670 | 1670 | +20.8% | 1808 | **1528** | +18.3% |

### LibBit

| Osaka | Tarn | upstream | osaka | ir | ir-clz | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| fls | **182** | 477 | 346 | 357 | 235 | -22.6% | **77** | 107 | -28.0% |
| clz | **178** | 505 | 342 | 391 | 228 | -21.9% | **51** | 78 | -34.6% |
| ffs | **198** | 447 | 387 | 267 | 228 | -13.2% | **92** | 122 | -24.6% |
| popCount | 272 | 418 | 414 | 252 | 252 | +7.9% | **147** | 170 | -13.5% |
| countZeroBytes | **234** | 409 | 406 | 294 | 294 | -20.4% | **88** | 122 | -27.9% |
| isPo2 | **177** | 405 | 401 | 406 | 406 | -55.9% | **73** | 105 | -30.5% |
| reverseBits | **406** | 731 | 727 | 688 | 688 | -41.0% | **301** | 450 | -33.1% |
| reverseBytes | **333** | 545 | 542 | 512 | 512 | -35.0% | **206** | 318 | -35.2% |
| commonBitPrefix | **229** | 552 | 382 | 526 | 360 | -36.4% | **83** | 144 | -42.4% |
| commonNibblePrefix | **222** | 558 | 388 | 582 | 416 | -42.8% | **96** | 156 | -38.5% |
| commonBytePrefix | **240** | 595 | 410 | 604 | 438 | -41.5% | **95** | 156 | -39.1% |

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
| dateToEpochDay | **233** | 505 | 500 | 367 | 367 | -36.5% | **194** | 285 | -31.9% |
| epochDayToDate | **367** | 687 | 684 | 532 | 532 | -31.0% | **306** | 404 | -24.3% |
| dateToTimestamp | **285** | 546 | 541 | 405 | 405 | -29.6% | **202** | 299 | -32.4% |
| timestampToDate | **419** | 797 | 787 | 606 | 606 | -30.9% | **314** | 412 | -23.8% |
| isLeapYear | **207** | 335 | 332 | 303 | 303 | -31.7% | **80** | 131 | -38.9% |
| daysInMonth | **261** | 404 | 400 | 377 | 377 | -30.8% | **112** | 161 | -30.4% |
| weekday | **245** | 389 | 386 | 336 | 336 | -27.1% | **74** | 101 | -26.7% |
| isSupportedDate | **358** | 574 | 568 | 408 | 408 | -12.3% | **168** | 258 | -34.9% |

### For each level and each turn

The difference of two rows, so without the entry, the arguments and the return:

| Gas | Tarn | upstream | osaka | ir |
| --- | ---: | ---: | ---: | ---: |
| `verify`, one more level (10 to 32) | **151.8** | 215.1 | 214.1 | 195.1 |
| `verifyCalldata`, one more level (10 to 32) | 151.8 | 122.0 | **121.0** | 124.0 |
| `rpow`, one more squaring (exponent 256 to 512) | 174 | 147 | 147 | **131** |
| `rpow`, one more squaring and product (255 to 511) | 251 | 231 | 231 | **228** |

ir-clz is the same as ir here.

### Where Tarn loses

- `rpow` with a long exponent, +7.1% to +20.8% as called and +4.0% to +18.3% by
  itself. A turn of its loop takes 23 gas more with a product and 43 more
  without.
- `verifyCalldata` from 3 levels on as called, +1.7% at 3 and +19.0% at 32, and
  in every row with the method alone. Of a call 23 gas are the test that the
  proof has fewer than 2^64 words. A level takes 30.8 gas more than in
  the best build. The compiler keeps the index and multiplies it anew in each
  turn, tests the end at the head of the loop and hashes a pair behind a
  branch. The original counts a pointer up, tests at the foot and finds the
  place of each word by arithmetic.
- By the entry alone, `popCount` (+7.9% as called), `sqrt` (+22.6%), `lnWad`
  (+0.2%, and +13.2% where it reverts) and `expWad` that is too large (+2.3%).
  By itself each takes less: -13.5%, -10.7%, -10.1%, -22.0% and -29.0%.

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
- The two compilers choose the order of their tables apart. The columns with the
  method alone leave that out.

No inlined form (`verbatim`) is measured here. It would have a table of its own,
since that path has only a check in Rust and no theorem.

### Size and deployment

| Runtime bytes | Tarn | upstream | osaka | ir | ir-clz | Against the smallest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| FixedPointMathLib | 2,049 | 2,319 | 2,065 | 2,058 | **1,847** | +10.9% |
| LibBit | **974** | 2,100 | 1,258 | 1,857 | 1,338 | -22.6% |
| MerkleProofLib | **347** | 686 | 662 | 496 | 496 | -30.0% |
| DateTimeLib | **794** | 1,204 | 1,177 | 865 | 865 | -8.2% |

What the bytes cost under Glamsterdam at 1,530 gas each. This is computed from
the sizes and not measured, and is without the rest of a creation:

| Gas for the code | Tarn | Smallest build of the original | Difference |
| --- | ---: | ---: | ---: |
| FixedPointMathLib | 3,134,970 | **2,825,910** | +309,060 |
| LibBit | **1,490,220** | 1,924,740 | -434,520 |
| MerkleProofLib | **530,910** | 758,880 | -227,970 |
| DateTimeLib | **1,214,820** | 1,323,450 | -108,630 |

FixedPointMathLib is larger than one of the four builds. All of Tarn's are builds
for gas: one with `opt = "size"` was not measured.

The figures are of these codes, which `make check` compares with what it built:

| Code | SHA-256 of `out/Witness.hex` |
| --- | --- |
| fixed-point | `34b6c5043172dad1105123f312a245af1f46ee850b1fc22f7d0ba94be6cd2837` |
| bit | `9079933ac0b73d8919d983e4c36d8a0f74159f8f6942dbcfff3b2052a3ebd1f8` |
| merkle | `0f65537f27cba0f705637db8f9a36b54754588194fe53ccb04a3c741ba952280` |
| date-time | `0f1e10b08aa2f05d2c7d93b06d879dbd96189d2640d12c578e8191abb577e20a` |

## What is checked by running

`make compare` sends the same calldata to Tarn's proved bytes and to all four
builds of the original, and asks for the same end and the same bytes, revert
data included:

- Eleven fuzz tests of 5,000 runs each with a fixed seed, over all 31 methods.
  They also cut words to random sizes, since random words alone are nearly all
  of 250 bits, and take products next to 2^256, quotients that fit by one,
  squares with their neighbours, real dates, and proofs with one bit
  or more of the root, the leaf or a sibling changed.
- Chosen edges: 18 words in every place of the products, the quotients and
  `rpow`, every bit by itself, both ends of `expWad`, the end of February in
  each year from 1599 to 2401, and proofs of words that are equal, 0 or the
  largest.
- For 10 of the methods, calldata of every length from none to all of it, with
  bytes after the arguments, and a call with value.
- Each custom error by its selector: `MulWadFailed`, `DivWadFailed`,
  `FullMulDivFailed`, `ExpOverflow`, `LnWadUndefined` and `RPowOverflow`.

Every argument here is a full word, `uint256`, `int256` or `bytes32`. So no
argument has upper bits that could be dirty, and all words are valid. Words that
are no date or no month have the same answers as in the original.

Two differences are in what no encoder writes, for the array of `verify` and
`verifyCalldata`. `testFuzz_encoding` holds Tarn to this and to the same answer everywhere else:

| Calldata | The original from solc | Tarn |
| --- | --- | --- |
| The offset of the array is no multiple of 32, or points into the three words before it | takes it where the array lies in the calldata | reverts with no data |
| `verify`, a length that is too large for memory | reverts with Panic(0x41) | reverts with no data |

The first is Tarn's ABI decoder, as [the user guide](../../docs/user-guide.md)
says, and is no choice of this contract.

## What is proved

`tarn build` proves for each contract, with axioms `[propext, Quot.sound]`
alone:

- `Verified.bytecode`: the runtime computes `dispatch` of Main.lean, for every
  call.
- `Verified.encodedCall`: calldata as Solidity encodes it reaches the method
  with those arguments.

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
| `isSupportedDate` | 1 for the dates from 1970 to the end of year 2^32 - 1, and 0 for all other words |

[DateProof.lean](date-time/formal/DateProof.lean) says of the source that the
numbers of the days are those of the calendar: 1970-01-01 is 0 and the date
after another has the next number.

What this does not cover:

- How close `expWad` and `lnWad` are to the real functions. What is proved is
  where they revert, that they return elsewhere and that `expWad` is 0 for small
  arguments, all in the source and not of the bytes.
- What `rpow`, `countZeroBytes`, `reverseBits`, `reverseBytes`,
  `commonNibblePrefix` and `commonBytePrefix` compute. For these there is the
  theorem that the bytes do what the source does, and the tests above.
- `dateToEpochDay` in the bytes, which DateProof.lean has in the source, and
  `epochDayToDate` by itself: `timestampToDate` is the same function of a day.
- That these are Solady's functions. No theorem mentions its Solidity: that is
  tested.
- Keccak-256. The hash is a parameter of the model, and nothing is said of
  collisions or of trees whose inner nodes pass as leaves.
- The theorems of Spec.lean are about calldata as Solidity encodes it. Of any
  other `Verified.bytecode` says that the bytes do what the source does.
- Gas is outside the model.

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

The audits of bit and date-time were taken on an earlier version of the library.
Their code is the same to the byte.

## How the source differs from the Solidity

The steps, the constants and the rounding are the original's. These differ:

- `rpow` is a `for` of 256 turns that stops when the exponent is 0, since the
  language has no `while`. The exponent has 256 bits, so nothing is cut off.
- `verify` reads the calldata.
- `fullMulDiv` tests the quotient first, and the first mask of `reverseBytes` is
  a constant, as [above](#what-a-gain-is-not).
- `Words.lean` names the operations on words, `add` or `shl`, since the source
  is a formula of the EVM as the original's assembly is.

### What is there for the compiler

| What | Where | Why |
| --- | --- | --- |
| Each operation of Words.lean is in `tx_inline` | [Words.lean](fixed-point/formal/Words.lean) | The reader takes no operators on words that a project defines. Without the attribute it says "cannot read the number 2^256", which does not name the cause |
| Words.lean and Encoded.lean are copies in three projects | [Makefile](Makefile) | A project reads only its own directory. `make copies` compares them |

### What Tarn cannot do yet

Met on the way and left as it is, with no change of the compiler:

1. A loop whose count is computed from a value that the loop also carries, with
   a branch in its turn, stops with "no head state at PC". That was `rpow` with
   `256 - clz(y)` turns.
2. Where a table is found by halves and `rpow` is its last method, the build stops
   with "the table has fewer methods".
3. Loops over calldata have no counted pointer and no test at the foot, and the
   pair of a Merkle tree is hashed behind a branch. These are what
   `verifyCalldata` loses.
4. `verifyMultiProof` and `verifyMultiProofCalldata` are not here. They take
   `bool[]`, which the decoder has no form for ("unsupported Tx argument
   bool[]"), and need a queue in memory that a loop carries ("a loop carries
   U256, Address, Bool, Bytes32 and signed values, not Array Nat").
5. `let` in a pure helper is copied to each use, so a helper that names a value
   has to be in `Tx`.
6. There is no `while`.
7. Offsets of arrays that solc takes and Tarn refuses, as in
   [the table above](#what-is-checked-by-running).

## Reproduce

From the root run `make build lean` once, then here:

```sh
make check      # Builds, theorems and Spec.lean of the four. No network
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
the seven files of [upstream.sha256](reference/upstream.sha256), compares each and puts
it where git ignores it. The contracts of [reference/src](reference/src) are
ours and call the original's libraries.

The proof that `fullMulDiv` is exact has its number theory from
[FullMathProof.lean](../uniswap-v3/formal/FullMathProof.lean) of this
repository, which is under MIT. Whom the original credits is in
[LICENSE](LICENSE).
