# Seaport 1.6 basic orders, cancellation and validation

This benchmark implements part of
[Seaport 1.6](https://github.com/ProjectOpenSea/seaport-core/tree/1a0a4758cced1d3de962817cd37c2387fb290eea),
under the [MIT license](LICENSE). It compares the same calls on Tarn, the full
upstream contract and two Solidity builds of the methods listed below.

[Main.lean](src/Main.lean) implements the contract in Lean. The compiler
proves that the bytecode computes that source. [Spec.lean](src/Spec.lean)
proves [what a call can do to storage](#what-is-proved). The comparison with
Solidity is empirical and has [known differences](#what-differs-from-the-original).

## What is here

| | |
| --- | --- |
| Methods | `fulfillBasicOrder`, `fulfillBasicOrder_efficient_6GL6yc`, `cancel`, `validate`, `getOrderHash`, `__activateTstore`, `incrementCounter`, `getOrderStatus`, `getCounter`, `getContractOffererNonce`, `information`, `name`, `receive` |
| Routes | all six of a basic order: ether or an ERC20 for an ERC721 or an ERC1155, and an ERC721 or an ERC1155 for an ERC20 |
| Basic order types | all four: open or restricted, full or partial |
| Signatures | 65 bytes, 64 bytes (EIP-2098), a tree of 2 to 2^24 orders, `isValidSignature` of a contract, and none where the offerer fills or the order is validated |
| Transfers | with a conduit and without one, and both in one order |
| Zones | `authorizeOrder` and `validateOrder` |

`cancel` accepts orders from the offerer or the zone and rejects contract orders.
`validate` skips contract orders and checks signatures for other orders unless
the caller is the offerer or the order is already validated. Both methods take
arrays. `getOrderHash` uses the supplied counter. Validation hashes the original
consideration items with the offerer's stored counter. Before hashing, it
checks that the full 256-bit original count is at most the supplied count.
The latter is masked to 32 bits, so the loop needs no separate 64-bit bound.
`test_validate_total` checks counts with bit 32 or 64 set and the maximum
256-bit value, as well as counts near the actual length.

Other paths to fill orders remain outside the port. These are `fulfillOrder`,
`fulfillAdvancedOrder`, `fulfillAvailableOrders`, `fulfillAvailableAdvancedOrders`,
`matchOrders` and `matchAdvancedOrders`.

## Results

Each row reports execution gas on Osaka, including calls to tokens, the zone,
wallet and conduits. The harness subtracts 21,000 and the standard calldata
charge from receipt gas after refunds. If any build hits the EIP-7623 calldata
floor, it measures all four through a relay and subtracts a call to STOP with
the same input. **Bold** marks the lowest figure in each row. Solidity builds
use via IR without metadata.

- Seaport 1.6: the full contract as its authors build it, solc 0.8.24 for Cancun
  with 4,294,967,295 runs. It has more methods to choose from.
- P1, authors: the same source and settings with the methods of this port alone,
  [P1.sol](reference/P1.sol).
- P1, 200 runs: solc 0.8.34 for Osaka. Tarn ranks layouts for 200 runs
  using its default Glamsterdam deployment price. Forge executes all four
  builds on Osaka.

| Osaka | Seaport 1.6 | P1, authors | P1, 200 runs | Tarn |
| --- | ---: | ---: | ---: | ---: |
| ETH to ERC721, no recipient | 58726 | 58726 | 58792 | **57657** |
| ETH to ERC721, 1 recipient | 69843 | 69843 | 69927 | **68951** |
| ETH to ERC721, 3 recipients | 92077 | 92077 | 92197 | **91557** |
| ETH to ERC1155, no recipient | 64933 | 64933 | 64999 | **63801** |
| ETH to ERC1155, 1 recipient | 76050 | 76050 | 76134 | **75095** |
| ETH to ERC1155, 3 recipients | 98284 | 98284 | 98404 | **97701** |
| ERC20 to ERC721, no recipient | 67094 | 67064 | 67251 | **66141** |
| ERC20 to ERC721, 1 recipient | 76976 | 76946 | 77160 | **76155** |
| ERC20 to ERC721, 3 recipients | 96740 | 96710 | 96978 | **96201** |
| ERC20 to ERC1155, no recipient | 73400 | 73370 | 73557 | **72323** |
| ERC20 to ERC1155, 1 recipient | 83282 | 83252 | 83466 | **82337** |
| ERC20 to ERC1155, 3 recipients | 103046 | 103016 | 103284 | **102383** |
| ERC721 to ERC20, no recipient | 67224 | 67194 | 67381 | **66138** |
| ERC721 to ERC20, 1 recipient | 77225 | 77195 | 77420 | **76152** |
| ERC721 to ERC20, 3 recipients | 97227 | 97197 | 97498 | **96198** |
| ERC1155 to ERC20, no recipient | 73459 | 73429 | 73616 | **72320** |
| ERC1155 to ERC20, 1 recipient | 83460 | 83430 | 83655 | **82334** |
| ERC1155 to ERC20, 3 recipients | 103462 | 103432 | 103733 | **102380** |
| ETH to ERC721, 1 recipient and 1 tip | 80807 | 80807 | 80909 | **79987** |
| ETH to ERC721, 1 recipient, EIP-2098 | 69881 | 69881 | 69980 | **68963** |
| ETH to ERC721, 1 recipient, by the offerer | 60862 | 60862 | 60940 | **59998** |
| information | 557 | 425 | 440 | **367** |
| name | **176** | **176** | 179 | 374 |
| getContractOffererNonce | 2575 | 2531 | 2558 | **2432** |
| information, on another chain | 697 | 565 | 580 | **473** |
| ETH to ERC721, 1 recipient, bulk of 2 | 70359 | 70359 | 70451 | **69390** |
| ETH to ERC721, 1 recipient, bulk of 1024 | 71813 | 71813 | 71920 | **71078** |
| ETH to ERC1155, 1 recipient, change | 82961 | 82961 | 83045 | **81963** |
| ETH to ERC1155, 1 recipient, ERC-1271 | 81289 | 81289 | 81375 | **80400** |
| ETH to ERC721, conduit | 76008 | 76008 | 76140 | **75209** |
| ERC20 to ERC721, conduit of the offerer | 83513 | 83483 | 83748 | **82517** |
| ERC20 to ERC721, one conduit for both | 95919 | 95889 | 96181 | **94768** |
| ERC20 to ERC721, two conduits | 79859 | 79829 | 80118 | **78719** |
| ETH to ERC721, 1 recipient, zone | 97106 | 97106 | 97214 | **96937** |
| ERC20 to ERC721, 1 recipient, validated before | 55988 | 55958 | 56163 | **55383** |
| getOrderStatus | 2465 | 2465 | 2498 | **2442** |
| fulfillBasicOrder, ETH to ERC721, 1 recipient | 70195 | 70063 | 70147 | **68934** |
| incrementCounter | 24012 | 24012 | 24017 | **23934** |
| getCounter | 2677 | 2567 | 2605 | **2387** |
| cancel, 1 order | 27101 | 26939 | 26993 | **25859** |
| cancel, 1 order validated before | 10001 | 9839 | 9893 | **8759** |
| cancel, 3 orders | 80242 | 80080 | 80254 | **77156** |
| getOrderHash, 1 item for 1 | 2187 | 2187 | 2157 | **1680** |
| getOrderHash, 3 items for 3 | 3341 | 3341 | 3335 | **2755** |
| validate, 1 order | 40571 | 40499 | 40458 | **38463** |
| validate, 1 order of 3 items for 3 | 48533 | 48461 | 48462 | **46125** |
| validate, 1 order validated before | 8078 | 8006 | 7960 | **6536** |
| validate, 1 order, ERC-1271 | 48243 | 48171 | 48132 | **46204** |
| validate, 2 orders and a contract order | 83286 | 83178 | 83115 | **77946** |
| runtime bytes | 23950 | 11280 | **9587** | 23219 |

Tarn uses the least gas on 48 of 49 calls. The exception is `name`, which
costs 198 gas more than the cheapest Solidity build. Across the 32 basic
fills, Tarn saves 169 to 1,132 gas per call compared with the lowest
Solidity figure in each row.

The deployed runtime consists of 23,091 bytes of code and 128 bytes of
immutables. That leaves 1,357 bytes below the EIP-170 limit. The creation
file contains a 203-byte constructor followed by the code, for 23,294 bytes
before constructor arguments.

## What is proved

The Lean kernel checks four theorems in [Statements.lean](src/Statements.lean).
Their dependencies are confined to `propext` and `Quot.sound`.

- `Verified.bytecode` connects the runtime to `Seaport.dispatch` for every
  call and every state of the account.
- `Verified.encodedCall` shows that a call with the encoding of a method's
  arguments runs that method. Both basic order methods, `cancel`, `validate`
  and `getOrderHash` decode raw calldata themselves. This theorem does not
  establish that those decoders match Solidity.
- `Created.bytecode` connects the constructor to `Seaport.create`. The
  constructor returns the runtime followed by four immutable words.
- `layoutLocked` checks the storage layout against
  [storage.lock.json](storage.lock.json).

[Spec.lean](src/Spec.lean) proves six properties of the deployed bytes using
`Tarn.EVM.Runs` with the same two dependencies. Each theorem quantifies over
the sender, calldata, block and state, subject to the assumptions below.

| Theorem | What it says | Assumes |
| --- | --- | --- |
| `runtime_effects` | A committed call leaves storage unchanged, adds the high half of the last block hash to the sender's counter, fills one open order, cancels orders or validates orders. Transient storage stays unchanged | `Reentered` |
| `runtime_guarded` | During a fill, a committed callback leaves both storage and transient storage unchanged | nothing |
| `runtime_spent` | An order that is cancelled or filled in any part keeps its filled fraction. Cancellation persists | `Reentered`, and that the slot is not that of the sender's counter |
| `runtime_counter` | A counter stays unchanged or its slot equals that of an order whose status changed | `Reentered`, and the counter slot differs from the sender's counter slot |
| `runtime_increment` | `incrementCounter` returns the new counter, stores it, logs it and does nothing else | the guard is open, no value, no static call |
| `runtime_increment_guarded` | It reverts with `NoReentrantCalls` while an order is being filled | no value |

For cancellation, each changed slot has an order hash whose preimage names
the sender as offerer or zone. The update clears validation, sets cancellation
and preserves the filled fraction. Validation sets only the validation flag
of an uncancelled status. The loop invariants also cover repeated slots.

`Reentered` assumes that a callee changes Seaport storage only by calling
Seaport, at any depth. This contract uses neither DELEGATECALL nor CALLCODE.
The counter theorem covers fills, cancellations and validations. Quantifying
over all order hashes would require the watched counter to avoid every
possible status slot. Instead a changed counter gives a specific order and
a proof that its status word changed. For the definitions see
[Model](src/Spec/Model.lean) and for the dispatch proof see
[Effects](src/Spec/Effects.lean).

The proofs do not establish Solidity equivalence, correct authorization
of every fill or validation, delivery of payments, or whether a valid order
will fill. Keccak-256 and ecrecover are parameters of the model. The model
does not calculate gas.

## What differs from the original

Forge passed 32 tests across four builds, including all 15 in
[Orders.t.sol](test/upstream/Orders.t.sol). The two fuzz tests each ran 200
cases with seed `0x5ea`. The harness compares outcomes, return or revert
data, committed logs, final storage and ether from the same starting state.

The following differences can affect callers.

- Malformed `validate` calldata can exhaust the upstream call's 5,000,000 gas
  while it copies an order. Tarn reads calldata on demand. It can revert
  with a different error or succeed when it skips a contract order or the
  offerer supplies an unused signature with a corrupt length. In these
  out-of-gas cases the mutation tests check storage and ether on failure,
  allowing different revert data. On success they compare the full result
  and effects with upstream on the unmodified order.
- 2^59 additional recipients or more revert with no data. The original runs out of
  gas.
- A reply of less than 32 bytes from a token, a zone, a conduit or a signer reads
  as zero. The original reads what is there and zeros after it.
- The data of a callee that reverts is always passed on. The original does so where
  the gas is enough to copy it.
- The constructor takes the hash of the creation code of a conduit as its second
  argument. The original asks the controller for it, and a constructor of Tarn
  makes no call.
- The guard always uses transient storage. Upstream also supports chains
  without EIP-1153 and checks `_tstoreInitialSupport` at each use. On Tarn,
  `__activateTstore` always reverts with `TStoreAlreadyActivated`.

The Lean implementation also arranges some operations differently.

- The items of the recipients are written by a loop for the event and by one for
  each call of the zone. The original writes them once and copies them. A list is
  not kept here across a write to storage or a reply.
- The original hashes the recipients that the offerer signed and writes the items of
  the event in one loop, and has a second loop for the items of the tips. Here one
  loop hashes the signed recipients. A second checks all recipient addresses
  and a third writes the event items. The primary consideration hash precedes
  the first loop. The offer and order hashes finish before the event buffer
  opens. This lets the proof generator check the loops in smaller pieces.
- For a conduit, one loop checks the ERC20 amounts in transfer order and
  another builds the call. This keeps error paths outside the buffer. When
  the NFT goes through a different conduit, the first amount is checked
  before sending it. Without a conduit, one loop checks and sends each
  ERC20 payment.
- `prepareBasicFulfillment` asks for `total < 2^59` before the loop over the signed
  recipients. The two checks before it say so already: `count` is at least `total`
  and below 2^59. No call reverts for this extra check.
- `BadSignatureV(uint8)` is written with its selector: `error!` has no type of
  eight bits.
- The two names of `fulfillBasicOrder` read the struct from the calldata by its
  places, as the original does, and ask by themselves for the size that solc asks
  for. Their one body is compiled twice, which costs size alone.

## Reproduce

Build Tarn with `make build` and `make lean` at the repository root.
Run the following commands from this benchmark with the same limits.

```sh
export LEAN_NUM_THREADS=1 CHECK_JOBS=1 CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2
make audit
make compare
```

`make audit` includes `make check`, which builds the code and proofs, compares
the storage layout with its lock and verifies the file digests. It then
runs the audit summary, a fresh runtime audit, one strict invocation for
all six runtime claims, and a fresh replay of `Spec`.

`make compare` checks the digests, builds the Solidity references with solc
0.8.24 and 0.8.34, runs Forge and checks every gas row against this file.
The first reference build fetches 45 source files and a license from three
pinned commits and checks [their hashes](reference/upstream.sha256).

## Measurements

On an Apple Silicon Mac, `/usr/bin/time -l` reported the following wall
times and peak resident sizes for the largest process in each command.
The runtime proof has 41 sibling checks that join in `Statements`.

| Command | Seconds | Peak RSS (bytes) |
| --- | ---: | ---: |
| `tarn build` | 2,131.36 | 3,207,921,664 |
| `lake build +Spec` | 6.17 | 1,776,861,184 |
| `tarn audit --summary` | 114.73 | 2,224,242,688 |
| `tarn audit` | 1,394.13 | 2,911,158,272 |
| `tarn audit --strict-axioms` with ten claims | 1,194.82 | 3,104,309,248 |
| `lake env leanchecker --fresh Spec` | 1,084.14 | 3,215,081,472 |

The fresh runtime audit checked 105 library pins and replayed the proofs
for the runtime and constructor. It matched the 23,091 bytes of code and
the 23,294 bytes of initcode to the verified definitions. For the strict
measurement we added four `--claim` arguments to the six in `make audit`.
These covered `Statements.Verified.bytecode`, `Statements.Verified.encodedCall`,
`Statements.Created.bytecode` and `Statements.layoutLocked`. All ten passed.
`layoutLocked` uses no axioms. The other nine use only `propext` and
`Quot.sound`.

| Proved file, as text | SHA-256 |
| --- | --- |
| out/Witness.hex | `899f66d90266fb9aa79c07af278e706b67d258aff35f335df3ae904fcca677b4` |
| out/Creation.hex | `ce1b11d48de7b4a205bfbbd8c296a3e918752a192f6b4445a620b7cfc2560140` |
