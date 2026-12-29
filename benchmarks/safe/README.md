# Safe v1.4.1 beside the original

All 30 methods, `receive` and `fallback` of the singleton of
[Safe v1.4.1](https://github.com/safe-global/safe-smart-account/tree/v1.4.1),
under LGPL-3.0-only. The licence is that of the original and not of this
repository: see [LICENSE](LICENSE).

[Main.lean](formal/Main.lean) is the contract in Lean, with the storage, the
checks, their order, the arithmetic, the calls, the events and the revert
strings of the original. The compiler proves that the bytecode computes that
source. Nothing is proved here about the source itself: see
[what is proved](#what-is-proved).

## Results

Gas of one call through the original `SafeProxy`, less that of the same
transaction where the singleton is only STOP. It is what a receipt says, so
refunds are off it. The callees are the same mocks for every build, and their
gas is in the figures. **Bold** is the lowest of a row. The builds are

- the original: the code at `0x41675C099F32341bf84BFc5382aF534df5C7461a`, solc
  0.7.6 without the optimizer. It is taken from the npm package of its authors
  and has the hash of the code on chain.
- solc 0.8.34 via IR with 200 and with 999,999 runs. The original source has no
  layout there, "stack too deep", since its assembly does not say that it is
  memory-safe. This is a copy that says so and is otherwise the same.
- solc 0.8.34 without the IR, from the source as it is, with the same runs.

| Osaka | original | IR, 200 | IR, 999999 | legacy, 200 | legacy, 999999 | Tarn |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| execTransaction, one signature short, reverts | 9857 | 10354 | 10103 | 10467 | 10287 | **8128** |
| execTransaction, signatures out of order, reverts | 18685 | 18823 | 18523 | 19078 | 18826 | **17030** |
| execTransaction, a stranger signs, reverts | 20937 | 21032 | 20719 | 21281 | 21017 | **19220** |
| execTransaction, before setup, reverts | 26724 | 27211 | 26960 | 27253 | 27073 | **25147** |
| checkSignatures, 2 | 13663 | 13576 | 13427 | 13547 | 13367 | **12466** |
| checkNSignatures, 1 | 5282 | 5147 | 5029 | 5306 | 5174 | **4413** |
| getTransactionHash | 2056 | 2597 | 2417 | 2423 | 2297 | **1002** |
| encodeTransactionData | 2437 | 2821 | 2641 | 2493 | 2364 | **1017** |
| domainSeparator | 528 | 1013 | 995 | 454 | 442 | **305** |
| getChainId | 296 | 237 | 234 | 250 | 250 | **223** |
| nonce | 2354 | 2586 | 2583 | 2343 | 2343 | **2306** |
| VERSION | 724 | 1097 | 1073 | 554 | 545 | **257** |
| signedMessages | 2534 | 2494 | 2491 | 2506 | 2506 | **2399** |
| approvedHashes | 2631 | 2740 | 2710 | 2672 | 2660 | **2459** |
| getStorageAt, 5 words | 12176 | 11840 | 11786 | 11795 | 11780 | **11228** |
| simulateAndRevert, reverts | 26920 | 27284 | 27227 | 27025 | 26971 | **26682** |
| addOwnerWithThreshold | 36718 | 36322 | 36247 | 36516 | 36417 | **35810** |
| addOwnerWithThreshold, a new threshold | 41037 | 40413 | 40338 | 40707 | 40608 | **39798** |
| addOwnerWithThreshold, by a stranger, reverts | 481 | 349 | 322 | 524 | 500 | **287** |
| addOwnerWithThreshold, an owner, reverts | 2880 | 2736 | 2675 | 2910 | 2817 | **2520** |
| removeOwner | 14984 | 15376 | 15273 | 14978 | 14877 | **14074** |
| removeOwner, a new threshold | 19303 | 19472 | 19369 | 19169 | 19068 | **18062** |
| removeOwner, threshold over the owners, reverts | 2693 | 3228 | 3193 | 2894 | 2837 | **2466** |
| removeOwner, wrong place in the list, reverts | 5038 | 5592 | 5515 | 5190 | 5118 | **4688** |
| swapOwner | 31482 | 31684 | 31540 | 31306 | 31147 | **30180** |
| changeThreshold | 8730 | 8637 | 8634 | 8596 | 8596 | **8396** |
| changeThreshold, over the owners, reverts | 2648 | 2651 | 2633 | 2650 | 2617 | **2420** |
| approveHash | 26377 | 26500 | 26482 | 26256 | 26244 | **26153** |
| approveHash, by a stranger, reverts | 2683 | 2860 | 2827 | 2615 | 2591 | **2467** |
| getOwners, 3 | 12415 | 12758 | 12554 | 12523 | 12379 | **11390** |
| getOwners, 10 | 29720 | 30238 | 29747 | 30227 | 29831 | **27273** |
| isOwner | 2654 | 2548 | 2509 | 2654 | 2618 | **2441** |
| getThreshold | 2405 | 2784 | 2781 | 2383 | 2383 | **2305** |
| setup, 1 owner | 116258 | 116784 | 116427 | 116554 | 116221 | **114768** |
| setup, 3 owners, threshold 2 | 162438 | 163580 | 162989 | 163012 | 162409 | **160262** |
| setup, 3 owners and a fallback handler | 184629 | 185764 | 185161 | 185181 | 184566 | **182390** |
| setup, 10 owners | 343217 | 346507 | 345085 | 344741 | 343181 | **338575** |
| setup, with a delegatecall | 211140 | 212091 | 211486 | 211598 | 210981 | **208688** |
| setup, pays ether | 187797 | 188876 | 188237 | 188481 | 187830 | **185208** |
| setup, pays a token | 219641 | 220678 | 220015 | 220313 | 219644 | **216873** |
| setup, a second time, reverts | 3280 | 4030 | 3847 | 3727 | 3619 | **2818** |
| setup, threshold over the owners, reverts | 3309 | 4076 | 3893 | 3777 | 3648 | **2846** |
| setup, threshold 0, reverts | 3335 | 4128 | 3945 | 3782 | 3674 | **2868** |
| setup, an owner twice in a row, reverts | 28435 | 29321 | 29033 | 28924 | 28612 | **27545** |
| setup, an owner twice, reverts | 51518 | 52372 | 51997 | 51930 | 51495 | **50130** |
| setup, delegatecall to no code, reverts | 161713 | 162401 | 161885 | 161720 | 161201 | **159283** |
| setup, delegatecall that fails, reverts | 162093 | 162639 | 162121 | 162069 | 161548 | **159523** |
| execTransaction, ether, 1 signature | 29704 | 29908 | 29596 | 30448 | 30208 | **27578** |
| execTransaction, ether, 2 signatures | 34802 | 34807 | 34464 | 35413 | 35125 | **32440** |
| execTransaction, ether, 3 signatures | 39278 | 39084 | 38710 | 39756 | 39420 | **36680** |
| execTransaction, ether, 4 signatures | 43737 | 43343 | 42938 | 44082 | 43698 | **40902** |
| execTransaction, ether, 5 signatures | 48232 | 47640 | 47204 | 48444 | 48012 | **45161** |
| execTransaction, 2 by eth_sign | 35150 | 35302 | 34923 | 35911 | 35623 | **32594** |
| execTransaction, the sender signs | 26419 | 26666 | 26342 | 27178 | 26926 | **24409** |
| execTransaction, 2 hashes approved before | 33724 | 33741 | 33374 | 34339 | 34003 | **31518** |
| execTransaction, a hash not approved, reverts | 17504 | 17646 | 17340 | 17878 | 17602 | **16025** |
| enableModule | 29527 | 29249 | 29179 | 29267 | 29192 | **28685** |
| getModulesPaginated, none | 3226 | 3668 | 3528 | 3312 | 3216 | **2689** |
| enableModule, a second time, reverts | 2851 | 2859 | 2801 | 2861 | 2801 | **2545** |
| disableModule | 7683 | 7831 | 7729 | 7553 | 7466 | **6793** |
| disableModule, wrong place in the list, reverts | 2905 | 3223 | 3145 | 2994 | 2922 | **2552** |
| isModuleEnabled | 2699 | 2548 | 2502 | 2705 | 2669 | **2441** |
| getModulesPaginated, all 6 | 18521 | 19179 | 18793 | 19021 | 18637 | **16471** |
| getModulesPaginated, 3 of 6 | 10905 | 11568 | 11288 | 11264 | 11024 | **9504** |
| getModulesPaginated, from no module, reverts | 2830 | 3079 | 3003 | 2842 | 2782 | **2516** |
| execTransactionFromModule | 63693 | 63591 | 63512 | 63723 | 63655 | **63101** |
| execTransactionFromModule, a delegatecall | 30693 | 30574 | 30495 | 30723 | 30655 | **30098** |
| execTransactionFromModule, the call fails | 7598 | 7507 | 7428 | 7628 | 7560 | **7015** |
| execTransactionFromModule, no module, reverts | 3205 | 3242 | 3151 | 3287 | 3209 | **2722** |
| execTransactionFromModuleReturnData | 64545 | 63927 | 63848 | 64178 | 64107 | **63270** |
| execTransaction, a contract signs | 33619 | 33125 | 32745 | 33979 | 33685 | **30162** |
| checkSignatures, a contract signs | 12662 | 12072 | 11886 | 12295 | 12109 | **10515** |
| checkSignatures, other data, reverts | 3835 | 4016 | 3914 | 3888 | 3792 | **3216** |
| execTransaction, a contract refuses, reverts | 17414 | 17046 | 16727 | 17532 | 17298 | **14679** |
| fallback, without a handler | 2363 | 2883 | 2883 | 2342 | 2342 | **2333** |
| setFallbackHandler | 23687 | 24139 | 24100 | 23721 | 23685 | **23495** |
| fallback, to a handler | 5427 | 5950 | 5950 | **5410** | **5410** | 5458 |
| fallback, the handler fails, reverts | 5429 | 5933 | 5933 | **5410** | **5410** | 5439 |
| receive | 1504 | 1474 | 1474 | 1491 | 1491 | **1419** |
| setGuard | 26836 | 27162 | 27108 | 26831 | 26771 | **26468** |
| setGuard, none | 3757 | 4108 | 4081 | 3801 | 3765 | **3609** |
| setGuard, no guard, reverts | 3649 | 4006 | 3937 | 3657 | 3597 | **3277** |
| execTransaction, a token transfer | 58772 | 58786 | 58443 | 59383 | 59095 | **56407** |
| execTransaction, 1,000 bytes of data | 51985 | 52106 | 51763 | 52596 | 52308 | **49591** |
| execTransaction, a delegatecall | 50918 | 50898 | 50555 | 51529 | 51241 | **48547** |
| execTransaction, changeThreshold | 31819 | 31737 | 31391 | 32296 | 32008 | **29123** |
| execTransaction, the call fails, reverts | 25959 | 26103 | 25745 | 26572 | 26284 | **23609** |
| execTransaction, the call fails, with safeTxGas | 27429 | 27481 | 27138 | 28037 | 27749 | **25066** |
| execTransaction, too little gas, reverts | 22224 | 22302 | 21977 | 22763 | 22475 | **20317** |
| execTransaction, with value | 34820 | 34825 | 34482 | 35431 | 35143 | **32458** |
| execTransaction, refund in ether | 35388 | 35362 | 34986 | 36049 | 35725 | **32637** |
| execTransaction, refund at the price of the block | 35388 | 35362 | 34986 | 36049 | 35725 | **32637** |
| execTransaction, refund to the origin | 35413 | 35390 | 35014 | 36074 | 35750 | **32673** |
| execTransaction, a refund that fails, reverts | 36079 | 36177 | 35786 | 36741 | 36417 | **33452** |
| execTransaction, refund in a token | 69381 | 69351 | 68951 | 70030 | 69688 | **66483** |
| execTransaction, refund in a token without answer | 69352 | 69313 | 68913 | 70002 | 69660 | **66446** |
| execTransaction, with a guard | 75296 | 75030 | 74594 | 75588 | 75207 | **71977** |
| execTransaction, the guard refuses, reverts | 35706 | 35229 | 34862 | 35695 | 35344 | **33069** |
| runtime bytes | 23579 | **10429** | 15358 | 12167 | 16624 | 16466 |

Of the 98 calls Tarn is the lowest on 96 and loses on two, both of which go
through `fallback` to a handler. Beside the code that is deployed it is lower on
the same 96.

**No column has the arithmetic of the deployed code and an optimizer.** Tarn wraps
where solc 0.7.6 does. The four builds of solc 0.8.34 check each `+`, `-` and `*`
of the same source and revert where it overflows, and pay for that. The original
wraps, but was compiled without the optimizer. So a part of what Tarn gains on
the builds of 0.8.34 is checks that it does not make. How much is not measured:
no solc 0.7.6 with its optimizer is in the table.

- Every way through `execTransaction` that returns costs less than all five
  builds: from 3.5% less for a token transfer to 7.9% where a contract signs.
  Five signatures cost 4.3% less and one 6.8%: the gain is in what is done once.
  The fourth and the fifth signature together cost Tarn 8,481 gas, and 8,494 in
  the cheapest build of solc.
- `getTransactionHash` costs 51% less and `encodeTransactionData` 57%, and a page
  of modules 11% to 16%.
- `setup` gains 1%: it is storage.
- The two rows that lose are `fallback` with a handler, by 48 gas where the
  handler answers and by 29 where it fails, beside solc 0.8.34 without the IR.
  Beside the deployed code it is 31 and 10. Without a handler `fallback` is the
  lowest, by 9.

### The order of the table

The build finds a method by halves of the selectors, with 13 forks and at most
three methods in a leaf. In the order of the source a call would pay 22 gas for
each method before its own, and `execTransaction` is the last of 30. A call that
no method takes goes through the forks and one leaf to `fallback`.

An earlier build kept the order of the source. Beside that one, of 16,255 bytes,
and before [the bound of a length](#the-bound-of-a-length), which is not in
either column:

| | in the order of the source | by halves |
| --- | ---: | ---: |
| execTransaction, ether, 2 signatures | 32943 | **32417** |
| nonce | 2700 | **2306** |
| fallback, to a handler | 5970 | **5458** |
| getThreshold | **2304** | 2305 |
| changeThreshold | **8372** | 8396 |
| swapOwner | **30134** | 30180 |
| removeOwner | **14008** | 14074 |
| addOwnerWithThreshold | **35741** | 35810 |

Those five methods stand at the head of the list. Their 12 rows above cost 1 to
69 gas more than they did, and each is still the lowest of its row. `receive`
costs the same and the other 85 rows cost less, by 19 to 526 gas.

### The bound of a length

An array or `bytes` of 2^64 elements or more reverts before the method runs, as in
the decoder of solc. That costs 23 gas for each such argument that was not
tested before on the way that a call takes. Beside the build before it, of 16,446
bytes, 12 rows of `setup`, which takes both, cost 46 more, 36 rows 23 more and 50
the same. The lowest build of each row is the one that it was.

### The nonce

`execTransaction` reads `nonce` for the hash and once more to add one, as the
original does. The second read stays in the code, for 100 gas. The compiler takes
out a read that repeats another, but forgets what it knows of the storage where
bytes are put together in memory, and between these two are the bytes that are
hashed.

### Size

The runtime has 16,466 bytes, 8,110 below the limit of EIP-170. The original has
23,579 bytes, 997 below it. solc 0.8.34 via IR with 200 runs is the smallest,
by 6,037 bytes. Tarn is built for gas (`opt = "gas"`, 200 runs).

## What is proved

[Statements.lean](formal/Statements.lean) has four theorems, checked by the
kernel and dependent on `propext` and `Quot.sound` alone:

- `Verified.bytecode`: for every call and every state of the account, the
  runtime does what `Safe.dispatch` of Main.lean says.
- `Verified.encodedCall`: a call with the encoding of a method's arguments runs
  that method.
- `Created.bytecode`: the same of the constructor, which returns that runtime.
- `layoutLocked`: the storage has the layout of
  [storage.lock.json](storage.lock.json), which is that of the original.

Not proved:

- that Main.lean is the Safe of the Solidity source. That is compared, in 98
  named calls, about as many without a row and two fuzz tests of 200 runs each.
- any property of a Safe, such as that no transaction runs without `threshold`
  signatures. There is no Spec here.
- Keccak-256 and ecrecover, which are parameters of the model, and gas, whose
  values are answers that the model leaves open. `SafeProxy` is outside.

## What differs from the original

Nothing in Main.lean computes a slot, leaves out a check or changes an algorithm
for the sake of gas or of the compiler. These are the differences.

Where solc 0.7.6 and 0.8 differ, this follows the code that is deployed for
arithmetic, and 0.8 for panics and decoding:

- Arithmetic wraps where the original's does, and `SafeMath` reverts with no
  data.
- What is an invalid opcode in 0.7.6, and takes all gas, is a `Panic` as in 0.8.
- An address, an enum or a `bytes4` with bits that it cannot have reverts, as in
  0.8. The original cuts the address and lets some of the others through.

What the language has no form for is written in another way:

- `getOwners` is a `for` over `ownerCount` and not a `while`. The state of the
  list decides both, and a list longer than the array panics in both.
- `getModulesPaginated` keeps the last module in a variable. The original reads
  it back from the array that it writes.
- A method cannot call another method of the table. So `changeThreshold`,
  `checkSignatures`, `checkNSignatures` and what the two calls from modules share
  are functions beside the methods.
- Lean reads both sides of `&&` and `||` first. Where the second reads storage,
  `andThen` and `orElse` of Main.lean keep the order of Solidity.
- `isValidSignature` is a static call over the encoding of its arguments,
  written out: a stub of `interface!` takes bytes of the calldata and not bytes
  in memory.
- Lengths that no transaction can pay for revert: a page or a list of 2^64
  words, 2^59 words of `getStorageAt`, and calldata or a reply of 2^64 bytes.
- `getOwners`, `getModulesPaginated`, `getStorageAt`, `checkSignatures`,
  `checkNSignatures` and `encodeTransactionData` are `nonpayable` in the ABI and
  `view` in the original. That they write nothing was seen by reading their
  source and is no theorem here. The type that says so has no loops and does not
  return bytes yet. The selectors are the same, but Solidity
  that imports the interface makes a CALL and not a STATICCALL.

`tx_dispatch` stands under `set_option maxRecDepth 64000`. The reader gives itself a
depth of 16,000, and with that it stops at this table of 30 methods. This is a
limit of Lean's elaborator: no theorem names it and the kernel does not see it.

## Reproduce

`make check` builds, proves and compares the storage with its lock. It needs no
network. `make reference` fetches the package of the authors, compares its hash
and that of the code with the one on chain, and needs solc 0.8.34. `make compare`
then runs all builds and fails where a figure here is another. `make audit`
is `tarn audit`.

With one thread of Lean the search for the code took 21 minutes and the proof
eight. `tarn build` puts the checks in three modules, `formal/Witness/Part1.lean` to
`Part3.lean`. The proof has 3.2 to 3.4 GB at its peak, and at most 3.5 GB with all that
runs beside it. In one module it has 3.4: the peak is that of one check, the loop over the
signatures in `checkSignatures`. The audit replays each module in a process of its
own and took eight minutes and 3.0 GB.

| Proved file, as text | SHA-256 |
| --- | --- |
| out/Witness.hex | `3c56eb0f0444aaa63904b4c1e9686002792d2f65ad5c392912aaea4d368abe6e` |
| out/Creation.hex | `7d1baa75422d7329898ba0741724e91031b7c691ca606f0a597a965190ff367b` |
