# Four contracts of Solady beside the original

`Ownable`, `OwnableRoles`, `ERC20` and `WETH` of
[Solady](https://github.com/Vectorized/solady) in Lean, each as a contract with
storage. [README.md](README.md) has the libraries, the pin of the original, its
builds and the licence, which are the same here.

The original of the first three is abstract: a contract inherits it. So each
stands here as the smallest contract that has all of it, and
[reference/src](reference/src) has the same one in Solidity over the original.

| Contract | Methods | What it adds to the original |
| --- | --- | --- |
| [ownable](ownable/formal/Main.lean) | All 7 | A constructor that names the first owner |
| [ownable-roles](ownable-roles/formal/Main.lean) | The 7 of Ownable and all 6 of its own | The constructor, and `checkRoles`, `checkOwnerOrRoles` and `checkRolesOrOwner`: empty methods behind the modifiers `onlyRoles`, `onlyOwnerOrRoles` and `onlyRolesOrOwner` |
| [erc20](erc20/formal/Main.lean) | All 12, EIP-2612 included | The name "Token", the symbol "TKN", and `mint` and `burn`, which anyone may call: a token to test with and none to deploy |
| [weth](weth/formal/Main.lean) | All 14 and `receive` | Nothing |

The slots are the original's, computed the same way, so either code can read what
the other one wrote. The tests rely on that.

## Results

Gas of one call from another contract with the account warm and its slots cold,
less that of the same call to a code that is only STOP. **Bold** is the lower of
Tarn and the lowest of the original's builds. The build ir-clz is the same as ir
to the byte, since nothing here uses CLZ. The columns of the method alone are
without what each entry spends to find it, as in [README.md](README.md#results).

| | Rows | Lower as called | Lower with the method alone |
| --- | ---: | ---: | ---: |
| ownable | 10 | 7 | 8 |
| ownable-roles | 18 | 17 | 17 |
| erc20 | 25 | 25 | 25 |
| weth | 25 | 20 | 24 of 24 |
| Together | 78 | 69 | 74 of 77 |

Most of each call is what the storage costs, which no compiler changes. That is
why the differences are small where a slot is written.

### Ownable

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| owner | 2303 | 2281 | 2280 | 2335 | +1.0% | **2148** | 2193 | -2.1% |
| ownershipHandoverExpiresAt | **2392** | 2541 | 2538 | 2477 | -3.4% | **2218** | 2272 | -2.4% |
| transferOwnership | **6644** | 7015 | 7012 | 7004 | -5.1% | **6599** | 6818 | -3.2% |
| transferOwnership, by another, reverts | **2229** | 2420 | 2417 | 2417 | -7.8% | **2184** | 2231 | -2.1% |
| transferOwnership to zero, reverts | **2246** | 2452 | 2449 | 2451 | -8.3% | **2201** | 2265 | -2.8% |
| renounceOwnership | **6635** | 6880 | 6877 | 6823 | -2.8% | **6568** | 6703 | -2.0% |
| requestOwnershipHandover | 23425 | 23443 | 23438 | 23407 | +0.1% | 23336 | **23331** | 0.0% |
| completeOwnershipHandover, no request, reverts | **4496** | 4592 | 4588 | 4587 | -2.0% | **4363** | 4423 | -1.4% |
| cancelOwnershipHandover | 6338 | 6341 | 6336 | 6323 | +0.2% | 6227 | **6219** | +0.1% |
| completeOwnershipHandover | **11909** | 12061 | 12056 | 12042 | -1.1% | **11776** | 11878 | -0.9% |

### OwnableRoles

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| grantRoles, the first | **25973** | 26284 | 26278 | 26032 | -0.2% | **25856** | 25934 | -0.3% |
| grantRoles, by another, reverts | **2295** | 2478 | 2474 | 2344 | -2.1% | **2178** | 2246 | -3.0% |
| grantRoles, more | **8873** | 9184 | 9178 | 8932 | -0.7% | **8756** | 8834 | -0.9% |
| revokeRoles | **8877** | 9222 | 9215 | 9081 | -2.2% | **8762** | 8873 | -1.3% |
| renounceRoles | 6759 | 6937 | 6931 | 6739 | +0.3% | **6623** | 6663 | -0.6% |
| rolesOf | **2336** | 2533 | 2530 | 2451 | -4.7% | **2220** | 2287 | -2.9% |
| hasAnyRole | **2379** | 2627 | 2623 | 2532 | -6.0% | **2245** | 2302 | -2.5% |
| hasAllRoles, no | **2388** | 2606 | 2602 | 2425 | -1.5% | **2253** | 2305 | -2.3% |
| onlyRoles | **2347** | 2458 | 2455 | 2569 | -4.4% | **2213** | 2229 | -0.7% |
| onlyRoles, reverts | **2360** | 2448 | 2444 | 2584 | -3.4% | **2226** | 2244 | -0.8% |
| onlyOwnerOrRoles, the owner | **2285** | 2471 | 2469 | 2488 | -7.5% | **2151** | 2170 | -0.9% |
| onlyOwnerOrRoles, a role | **4472** | 4649 | 4646 | 4672 | -3.7% | **4338** | 4354 | -0.4% |
| onlyRolesOrOwner, a role | **2351** | 2481 | 2478 | 2415 | -2.7% | **2216** | 2229 | -0.6% |
| onlyRolesOrOwner, the owner | **4470** | 4605 | 4602 | 4540 | -1.5% | **4335** | 4354 | -0.4% |
| owner | **2264** | 2359 | 2358 | 2477 | -4.0% | **2149** | 2181 | -1.5% |
| transferOwnership | **6713** | 7072 | 7069 | 7205 | -5.0% | **6599** | 6821 | -3.3% |
| requestOwnershipHandover | **23452** | 23532 | 23527 | 23473 | -0.1% | 23336 | **23331** | 0.0% |
| completeOwnershipHandover | **11891** | 12118 | 12113 | 12243 | -1.8% | **11776** | 11881 | -0.9% |

### ERC20

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| transfer, to a new holder | **29258** | 29505 | 29499 | 29509 | -0.8% | **29095** | 29191 | -0.3% |
| transfer | **12158** | 12405 | 12399 | 12409 | -1.9% | **11995** | 12091 | -0.8% |
| transfer, too much, reverts | **2411** | 2563 | 2557 | 2644 | -5.7% | **2248** | 2326 | -3.4% |
| approve | **24219** | 24469 | 24462 | 24261 | -0.2% | **24055** | 24163 | -0.4% |
| approve of Permit2, reverts | **258** | 430 | 425 | 296 | -12.8% | **94** | 198 | -52.5% |
| transferFrom, no allowance, reverts | **2483** | 2711 | 2705 | 2611 | -4.9% | **2313** | 2469 | -6.3% |
| transferFrom by Permit2 | **12205** | 12529 | 12523 | 12352 | -1.2% | **12035** | 12210 | -1.4% |
| transferFrom | **17332** | 17668 | 17662 | 17523 | -1.1% | **17162** | 17381 | -1.3% |
| transferFrom, infinite allowance | **14394** | 14730 | 14724 | 14571 | -1.2% | **14224** | 14429 | -1.4% |
| permit | **49989** | 50453 | 50441 | 50346 | -0.7% | **49815** | 50006 | -0.4% |
| permit, expired, reverts | **319** | 707 | 698 | 681 | -53.2% | **145** | 341 | -57.5% |
| permit, not signed, reverts | **6044** | 6473 | 6461 | 6424 | -5.9% | **5870** | 6084 | -3.5% |
| balanceOf | **2327** | 2567 | 2564 | 2551 | -8.8% | **2220** | 2299 | -3.4% |
| allowance | **2404** | 2785 | 2780 | 2816 | -13.5% | **2276** | 2457 | -7.4% |
| allowance of Permit2 | **235** | 625 | 620 | 658 | -62.1% | **107** | 299 | -64.2% |
| totalSupply | **2273** | 2349 | 2348 | 2292 | -0.8% | **2143** | 2162 | -0.9% |
| nonces | **2349** | 2589 | 2586 | 2573 | -8.7% | **2220** | 2299 | -3.4% |
| DOMAIN_SEPARATOR | **290** | 419 | 418 | 403 | -28.0% | **161** | 217 | -25.8% |
| name | **175** | 483 | 396 | 374 | -53.2% | **67** | 254 | -73.6% |
| symbol | **196** | 492 | 405 | 605 | -51.6% | **67** | 287 | -76.7% |
| decimals | **173** | 222 | 221 | 233 | -21.7% | **43** | 58 | -25.9% |
| mint | **12091** | 12361 | 12356 | 12226 | -1.1% | **11928** | 12018 | -0.7% |
| mint, too much, reverts | **2353** | 2576 | 2572 | 2485 | -5.3% | **2190** | 2277 | -3.8% |
| burn | **12081** | 12196 | 12192 | 12163 | -0.7% | **11924** | 11933 | -0.1% |
| burn, too much, reverts | **2390** | 2458 | 2454 | 2480 | -2.6% | **2233** | 2250 | -0.8% |

### WETH

| Osaka | Tarn | upstream | osaka | ir | Against the lowest | Tarn, method alone | Lowest, method alone | Method alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| transfer, to a new holder | **29275** | 29483 | 29477 | 29487 | -0.7% | **29103** | 29191 | -0.3% |
| transfer | **12175** | 12383 | 12377 | 12387 | -1.6% | **12003** | 12091 | -0.7% |
| transfer, too much, reverts | **2431** | 2541 | 2535 | 2622 | -4.1% | **2259** | 2326 | -2.9% |
| approve | 24266 | 24469 | 24462 | 24261 | 0.0% | **24059** | 24163 | -0.4% |
| approve of Permit2, reverts | 302 | 430 | 425 | 296 | +2.0% | **95** | 198 | -52.0% |
| transferFrom, no allowance, reverts | **2508** | 2711 | 2705 | 2611 | -3.9% | **2335** | 2469 | -5.4% |
| transferFrom by Permit2 | **12221** | 12529 | 12523 | 12352 | -1.1% | **12048** | 12210 | -1.3% |
| transferFrom | **17348** | 17668 | 17662 | 17523 | -1.0% | **17175** | 17381 | -1.2% |
| transferFrom, infinite allowance | **14419** | 14730 | 14724 | 14571 | -1.0% | **14246** | 14429 | -1.3% |
| permit | **50034** | 50453 | 50441 | 50346 | -0.6% | **49817** | 50006 | -0.4% |
| permit, expired, reverts | **363** | 707 | 698 | 681 | -46.7% | **146** | 341 | -57.2% |
| permit, not signed, reverts | **6082** | 6473 | 6461 | 6424 | -5.3% | **5865** | 6084 | -3.6% |
| balanceOf | **2393** | 2545 | 2542 | 2529 | -5.4% | **2221** | 2299 | -3.4% |
| allowance | **2441** | 2785 | 2780 | 2815 | -12.2% | **2270** | 2456 | -7.6% |
| allowance of Permit2 | **274** | 625 | 620 | 657 | -55.8% | **103** | 298 | -65.4% |
| totalSupply | 2311 | 2349 | 2348 | 2292 | +0.8% | **2138** | 2172 | -1.6% |
| nonces | **2410** | 2567 | 2564 | 2551 | -5.5% | **2219** | 2299 | -3.5% |
| DOMAIN_SEPARATOR | **343** | 441 | 440 | 425 | -19.3% | **152** | 217 | -30.0% |
| name | **213** | 483 | 396 | 374 | -43.0% | **62** | 278 | -77.7% |
| symbol | **212** | 537 | 450 | 583 | -52.9% | **62** | 289 | -78.5% |
| decimals | **210** | 244 | 243 | 255 | -13.6% | **38** | 69 | -44.9% |
| deposit | **12093** | 12107 | 12104 | 12264 | -0.1% | **11902** | 11946 | -0.4% |
| receive | **11936** | 12022 | 12020 | 11978 | -0.4% | | | |
| withdraw | 18954 | 19049 | 19043 | 18941 | +0.1% | **18753** | 18777 | -0.1% |
| withdraw, too much, reverts | 2435 | 2480 | 2476 | 2420 | +0.6% | **2234** | 2256 | -1.0% |

`receive` has no selector, so there is no entry to take off.

### Where Tarn loses

- **OwnableRoles**: `renounceRoles` as called, by 20 gas, and
  `requestOwnershipHandover` with the method alone, by 5. The build finds its 16
  methods by halves of the selectors, with 7 forks, and so does solc. Beside a build
  that asks for them in the order of the source, of 1,196 bytes, 16 rows cost 21 to
  240 gas less and two more: `transferOwnership` 66 and `requestOwnershipHandover`
  24, which that order asks for early.
- **Ownable** has seven methods, asked for in the order of the source:
  `owner`, the sixth, loses 23 gas.
- **`requestOwnershipHandover` and `cancelOwnershipHandover`** lose 5 to 8 gas
  with the method alone too. These hash one slot, write it and log.
- **WETH**: `approve`, `approve` of Permit2, `totalSupply` and both rows of
  `withdraw` lose 5 to 19 gas as called. All are lower with the method alone.

### Size and deployment

| Runtime bytes | Tarn | upstream | osaka | ir | Against the smallest |
| --- | ---: | ---: | ---: | ---: | ---: |
| ownable | **533** | 734 | 712 | 673 | -20.8% |
| ownable-roles | **1,237** | 1,609 | 1,563 | 1,357 | -8.8% |
| erc20 | **1,720** | 2,497 | 2,417 | 2,236 | -23.1% |
| weth | **1,762** | 2,683 | 2,587 | 2,268 | -22.3% |

At the 1,530 gas that a byte of code costs under Glamsterdam that is 214,200,
183,600, 789,480 and 774,180 gas less than the smallest build. This is computed
from the sizes and not measured, and is without the rest of a creation.

The figures are of these codes, which `make check` compares with what it built:

| Code | SHA-256 of `out/Witness.hex` |
| --- | --- |
| ownable | `125cca18c1c4b693d9322d5b5f7588464d2e9919304096394b806c057b49182c` |
| ownable-roles | `0f6da1b94518b404cac59ec3a8c8569984448f6a117fb7171c8aefbacf7994ce` |
| erc20 | `f7382e721d1806faba22503f21ae68aa5236b0d08181dffca326cf18158f14a5` |
| weth | `634dc6322ecc97e88fc9f66b2ff98e2dc6281f4789c15bd28bd4b078459213e5` |

## What is checked by running

`make compare` puts Tarn's proved bytes and three builds of the original at one
address in turn. Each call starts from the same state for each of them and has to
end the same way: the same returned bytes or revert data, the same logs, the same
words in every slot that either wrote, and the same balances. The state then goes
on with what one of the four did, each in its turn.

- 6 fuzz tests of 5,000 runs with a fixed seed. In four a run is a series of calls
  by a few accounts, of a token with Permit2 among them and of Ownable with time
  between the calls. In the other two it is a `permit` with a real signature, or
  with one part of it wrong. After each call of WETH the supply is compared with
  its ether.
- Chosen edges: a handover in its last second and one second later, roles of all
  bits, transfers to oneself, to zero and of more than there is, the infinite
  allowance, Permit2 in each of its cases, a permit used twice, sent late, by
  another key or with the other `s`, the domain on two chains, a mint that
  overflows, a receiver that takes no ether, and one that withdraws again while it
  is paid.
- For each method calldata of every length from none to all of it, with bytes
  after it, with value, and in a static frame.
- The constructors: the same runtime, storage and log for each build.

31 tests, 21 of them with chosen inputs besides the 6 that are fuzzed and the 4
that measure. That they catch a wrong code was tried by hand: one byte changed in a
topic, a seed of a slot, the 48 hours or an error makes each suite fail.

## What is proved

`tarn build` proves `Verified.bytecode`, that the runtime does what `dispatch` of
Main.lean does for every call and every state, `Verified.encodedCall`, that
calldata as Solidity encodes it reaches its method, and for a constructor
`Created.bytecode`. What that is good for is in the Spec of each. All of it has
the axioms `[propext, Quot.sound]` alone, and the theorems marked with a star are
about the deployed bytes.

| Contract | Theorem | Says |
| --- | --- | --- |
| both with an owner | `owner_only`, `transfer_result`, `transfer_zero`, `renounce_result` | The three methods of the owner revert with `Unauthorized` for anyone else. For the owner they set the next one, log it and write no other slot. Zero is refused |
| | `request_result`, `cancel_result`, `complete_result`, `complete_late` | A request lasts 48 hours and is of its sender alone. The owner completes it once, and not when it is over |
| | `runtime_create` * | The constructor returns exactly the runtime and sets the owner that its argument names |
| ownable | `runtime_stranger` * | Whatever anyone but the owner sends, no slot changes but the one of its own request. With `owner_stays` the owner stays |
| | `runtime_transfer` * | `transferOwnership` by the owner in the bytes |
| ownable-roles | `admin_only`, `grant_result`, `revoke_result`, `renounce_result` | Only the owner gives roles or takes them from others. Each bit is afterwards what it should be, for one account |
| | `roles_check`, `owner_check`, `roles_answers` | Whom each modifier lets through, and what `hasAnyRole` and `hasAllRoles` answer |
| | `runtime_stranger` * | Whatever anyone but the owner sends, it has no role that it had not, and the owner, the roles of others and their requests are as they were |
| | `runtime_grant` * | `grantRoles` by the owner in the bytes |
| erc20 and weth | `transfer_result`, `transferFrom_result`, `approve_result` | Each way in which the method can end: what moved, which allowance was used, which error with which cause. No other slot changed |
| | `permit_result` | A permit that returns had the owner's signature over these values, this chain, this contract and the nonce at hand, and used the nonce up. Else it ends with the error for its cause |
| | `no_overflow` | The unchecked sum of a receiver's balance never wraps where the supply is the sum of the balances |
| erc20 | `runtime_every_call` * | After any call the supply is still the sum of the balances, only `mint` and `burn` changed it, and nobody but the sender lost more than they allowed the sender. Permit2 is allowed everything |
| | `runtime_transfer` *, `runtime_transferFrom` *, `runtime_permit` * | These three in the bytes |
| weth | `runtime_receive` *, `deposit_result` | As many new tokens as wei sent |
| | `runtime_withdraw` * | The tokens are gone first. Then exactly as many wei go to the caller, and where that fails all is undone |
| | `runtime_solvent` * | After any call the contract has at least as much ether as there are tokens, whoever a withdrawal pays and however deep that one calls WETH again. `redeemable`: so there is ether for all that anyone holds |

What this does not cover:

- The sum of the balances is over a finite set of accounts that has everyone whom
  the calls name, and it is assumed that their slots differ (`Apart`). That is
  what Solidity takes for granted of Keccak-256, whose hash is a parameter here. It
  cannot be said of all 2^160 accounts: of so many some two share a slot, if the
  hash behaves as a random one. Each Spec has a state in which all of its
  assumptions hold.
- That others change WETH only by calling it or by sending it ether is assumed in
  `runtime_solvent` (`Touched`), as the rules of the EVM say for a contract
  without DELEGATECALL. Calls that name more accounts than the set has are not in
  it.
- Whether an account signed a permit. The answer of ecrecover is a parameter.
- That these are Solady's contracts. No theorem mentions its Solidity: that is
  tested.
- Gas, and that a call with enough of it does not run out.

## Time and memory

One process at a time, with `LEAN_NUM_THREADS=1`, on an Apple Silicon Mac with
other work on it. The memory is the peak of the largest process and that of all
together. The build is `tarn build`, without the Spec, which takes 2 to 5 s more
at 1.5 GB.

| Contract | Build and proof | Peak memory | `make audit` of it alone, with two fresh replays | Peak memory |
| --- | ---: | ---: | ---: | ---: |
| ownable | 8 s | 1,859 / 1,932 MB | 229 s | 2,219 / 2,283 MB |
| ownable-roles | 12 s | 1,917 / 1,973 MB | 353 s | 2,614 / 2,668 MB |
| erc20 | 9 s | 1,832 / 1,905 MB | 325 s | 2,813 / 2,865 MB |
| weth | 8 s | 1,835 / 1,908 MB | 312 s | 2,797 / 2,856 MB |

## How the source differs from the Solidity

- **`WETH` has no `Deposit` and `Withdrawal`.** That is no difference: Solady's
  has none either. It logs the `Transfer` of a mint and of a burn, unlike WETH9.
- **What a contract overrides is fixed.** `_guardInitializeOwner` is off,
  `_ownershipHandoverValidFor` is 48 hours, `_givePermit2InfiniteAllowance` is on
  and `_versionHash` is that of "1", as in the original unless it is overridden.
  The hooks `_beforeTokenTransfer` and `_afterTokenTransfer` are empty there and
  absent here.
- **The hash of the name is a constant**, in Main.lean and through
  `_constantNameHash` in the Solidity beside it. Without that the original hashes
  its name in each `permit` and would cost more.
- **`OwnableRoles` is without its internal functions**: `_setRoles`,
  `_rolesFromOrdinals` and `_ordinalsFromRoles`, which no method reaches.
  `_spendAllowance`, `_transfer` and `_approve` of `ERC20` neither.
- **A call of ecrecover that fails**, which on a real chain is only for want of
  gas, reverts here with no data and in the original with `InvalidPermit`. The
  model asks for that. No test reaches it.
- **A signature of nobody**, for which ecrecover answers with no bytes, is refused
  here because the signer is zero. The original then compares `owner` with the
  digest itself. The two differ only for an `owner` equal to the digest.
- `transferFrom` and `burn` are written with the parts that `transfer` and `mint`
  have too. The order of the checks and of the writes is the original's.

## What Tarn cannot do yet

Met on the way and left as it is, with no change of the compiler and no trick in
the source:

1. A `View` cannot hash packed bytes ("unsupported Tx primitive"), so what reads a
   slot of a mapping of this layout is a `Query`. The ABI says `view` either way.
2. A read-only method with an `if` or a test that reverts has to be a `Query` too, as
   the empty methods behind the modifiers are.
3. `tarn_do` refuses `boolWord` of a comparison of words, and `hasAnyRole` and
   `hasAllRoles` return from two branches.
4. `|||`, `&&&` and `^^^` on `U256` are refused with "cannot read the number
   2^256", which does not name the cause. The roles are computed with `wor`, `wand`
   and `wxor` on the words.
5. A helper of another file needs a line `tx_inline`, and a project reads only its
   own directory. So Owned.lean and Token.lean are copies in two projects each, and
   `make copies` compares them.
6. The rules of `tx_spec` have none for a `Query` with a packed hash. Each Spec has
   its own (`slot_wp`), of a few lines.
