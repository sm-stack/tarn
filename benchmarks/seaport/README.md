# The basic orders of Seaport 1.6 beside the original

The basic-order path of
[Seaport 1.6](https://github.com/ProjectOpenSea/seaport-core/tree/1a0a4758cced1d3de962817cd37c2387fb290eea),
under MIT: see [LICENSE](LICENSE). It is a part of Seaport and no replacement for
it. [What is here](#what-is-here) says which part.

[Main.lean](formal/Main.lean) is the contract in Lean, with the storage, the
checks, their order, the calls, the events and the errors of the original. The
compiler proves that the bytecode computes that source, and
[Spec.lean](formal/Spec.lean) proves of the bytecode what a call can do to the
storage: see [what is proved](#what-is-proved).

## What is here

| | |
| --- | --- |
| Methods | `fulfillBasicOrder`, `fulfillBasicOrder_efficient_6GL6yc`, `incrementCounter`, `getOrderStatus`, `getCounter`, `getContractOffererNonce`, `information`, `name`, `receive` |
| Routes | all six of a basic order: ether or an ERC20 for an ERC721 or an ERC1155, and an ERC721 or an ERC1155 for an ERC20 |
| Order types | all four: open or restricted, full or partial |
| Signatures | 65 bytes, 64 bytes (EIP-2098), a tree of 2 to 2^24 orders, `isValidSignature` of a contract, and none where the offerer fills or the order is validated |
| Transfers | with a conduit and without one, and both in one order |
| Zones | `authorizeOrder` and `validateOrder` |

Not here, and so the second part of the port:

- `fulfillOrder`, `fulfillAdvancedOrder`, `fulfillAvailableOrders`,
  `fulfillAvailableAdvancedOrders`, `matchOrders` and `matchAdvancedOrders`,
  with criteria, partial fills, ascending and descending amounts and contract
  orders.
- `cancel` and `validate`. A status that says cancelled or validated is read as
  the original reads it, but nothing here writes one.
- `getOrderHash` and `__activateTstore`.

Those need more of the compiler: arrays of structs that have arrays in them, and
memory that a method writes and changes again.

## Results

Gas of one call, less that of the same transaction to a contract that is only
STOP. It is what a receipt says, so refunds are off it. The tokens, the zone, the
wallet and the conduits are the same for every build, and their gas is in the
figures. **Bold** is the lowest of a row. All builds are via IR and without
metadata:

- Seaport 1.6: the full contract as its authors build it, solc 0.8.24 for Cancun
  with 4,294,967,295 runs. It has more methods to choose from.
- P1, authors: the same source and settings with the methods of this port alone,
  [P1.sol](reference/P1.sol).
- P1, 200 runs: that from solc 0.8.34 for Osaka. Tarn is built for 200 runs too.

| Osaka | Seaport 1.6 | P1, authors | P1, 200 runs | Tarn |
| --- | ---: | ---: | ---: | ---: |
| ETH to ERC721, no recipient | 51790 | 51763 | 51842 | **50668** |
| ETH to ERC721, 1 recipient | 62415 | 62388 | 62485 | **61418** |
| ETH to ERC721, 3 recipients | 83701 | 83674 | 83807 | **82955** |
| ETH to ERC1155, no recipient | 57979 | 57952 | 58031 | **56794** |
| ETH to ERC1155, 1 recipient | 68604 | 68577 | 68674 | **67544** |
| ETH to ERC1155, 3 recipients | 89908 | 89881 | 90014 | **89099** |
| ERC20 to ERC721, no recipient | 59798 | 59741 | 59941 | **58696** |
| ERC20 to ERC721, 1 recipient | 69188 | 69131 | 69358 | **68163** |
| ERC20 to ERC721, 3 recipients | 88004 | 87947 | 88228 | **87134** |
| ERC20 to ERC1155, no recipient | 66104 | 66047 | 66247 | **64878** |
| ERC20 to ERC1155, 1 recipient | 75494 | 75437 | 75664 | **74345** |
| ERC20 to ERC1155, 3 recipients | 94310 | 94253 | 94534 | **93316** |
| ERC721 to ERC20, no recipient | 59928 | 59871 | 60071 | **58693** |
| ERC721 to ERC20, 1 recipient | 69437 | 69380 | 69618 | **68160** |
| ERC721 to ERC20, 3 recipients | 88491 | 88434 | 88748 | **87131** |
| ERC1155 to ERC20, no recipient | 66163 | 66106 | 66306 | **64875** |
| ERC1155 to ERC20, 1 recipient | 75672 | 75615 | 75853 | **74342** |
| ERC1155 to ERC20, 3 recipients | 94744 | 94687 | 95001 | **93331** |
| ETH to ERC721, 1 recipient and 1 tip | 72905 | 72878 | 72993 | **71926** |
| ETH to ERC721, 1 recipient, EIP-2098 | 62663 | 62636 | 62748 | **61640** |
| ETH to ERC721, 1 recipient, by the offerer | 55198 | 55171 | 55262 | **54270** |
| information | 461 | 285 | 300 | **271** |
| name | **80** | **80** | 83 | 190 |
| getContractOffererNonce | 1945 | 1863 | 1890 | **1799** |
| information, on another chain | 601 | 425 | 440 | **377** |
| ETH to ERC721, 1 recipient, bulk of 2 | 62163 | 62136 | 62241 | **61085** |
| ETH to ERC721, 1 recipient, bulk of 1024 | 56687 | 56660 | 56780 | **56131** |
| ETH to ERC1155, 1 recipient, change | 75515 | 75488 | 75585 | **74412** |
| ETH to ERC1155, 1 recipient, ERC-1271 | 75013 | 74986 | 75085 | **74027** |
| ETH to ERC721, conduit | 68202 | 68175 | 68320 | **67298** |
| ERC20 to ERC721, conduit of the offerer | 75347 | 75290 | 75568 | **74107** |
| ERC20 to ERC721, one conduit for both | 86901 | 86844 | 87149 | **85346** |
| ERC20 to ERC721, two conduits | 71807 | 71750 | 72052 | **70450** |
| ETH to ERC721, 1 recipient, zone | 89300 | 89273 | 89394 | **89036** |
| ERC20 to ERC721, 1 recipient, validated before | 49964 | 49934 | 50152 | **49183** |
| getOrderStatus | 1619 | 1619 | 1652 | **1596** |
| fulfillBasicOrder, ETH to ERC721, 1 recipient | 62695 | 62489 | 62586 | **61331** |
| incrementCounter | 23916 | 23965 | 23970 | **23839** |
| getCounter | 2029 | 1866 | 1893 | **1736** |
| runtime bytes | 23950 | 8581 | **7333** | 17655 |

Of the 39 calls Tarn is the lowest on 38 and loses on one.

- A fill costs 0.3% to 2.1% less than the cheapest build of the original, 237 to
  1,498 gas. Most of a fill is storage, the calls of tokens and ecrecover, which
  every build pays alike. The gain is the least where a zone is called twice: the
  items of the recipients are written again for each call.
- `name` costs 110 gas more. It stands last of the eight methods of the table, and a
  call pays 22 gas for each one before its own.
- That order is the order of the source, and a known gap of the compiler. The build
  says `[dispatch] in the order of the source: a test of the table compares
  otherwise`, and makes no binary search. The selector of
  `fulfillBasicOrder_efficient_6GL6yc` is `0x00000000`, so its test is one for zero,
  and `asksFor` in `Tx/Asking.lean` knows only a comparison with a number. So the
  place in the list decides what each method pays before it starts, `name` included.
- The runtime is more than twice that of the same methods from solc, and 6,921 bytes
  below the limit of EIP-170. The one body behind both names of `fulfillBasicOrder` is
  in it twice, and Tarn is built for gas (`opt = "gas"`, 200 runs).

## What is proved

[Statements.lean](formal/Statements.lean) has four theorems, checked by the
kernel and dependent on `propext` and `Quot.sound` alone:

- `Verified.bytecode`: for every call and every state of the account, the
  runtime does what `Seaport.dispatch` of Main.lean says.
- `Verified.encodedCall`: a call with the encoding of a method's arguments runs
  that method. Both names of `fulfillBasicOrder` take the calldata as it is, so
  for them it says nothing of the struct.
- `Created.bytecode`: the same of the constructor, which returns that runtime
  and four words after it.
- `layoutLocked`: the storage has the layout of
  [storage.lock.json](storage.lock.json), which is that of the original.

[Spec.lean](formal/Spec.lean) has six more about the deployed bytes, as
`Tarn.EVM.Runs`. They depend on the same two axioms. The sender, the calldata, the
block and the state are arbitrary in each:

| Theorem | What it says | Assumes |
| --- | --- | --- |
| `runtime_effects` | A call that commits changed nothing in storage, or raised the sender's own counter by the high half of the last block hash, or filled one order that was neither cancelled nor filled in part. No other word changed, and transient storage is as it was | `Reentered` |
| `runtime_guarded` | While an order is being filled, a call that commits changed no word of storage or transient storage. So a token, a zone or a recipient that calls back cannot fill, count or unlock | nothing |
| `runtime_spent` | An order that is cancelled or filled in any part keeps its status, whoever calls | `Reentered`, and that the slot is not that of the sender's counter |
| `runtime_counter` | A call leaves the counter of every other account | `Reentered`, and that its slot is no order's and not the sender's |
| `runtime_increment` | `incrementCounter` returns the new counter, stores it, logs it and does nothing else | the guard is open, no value, no static call |
| `runtime_increment_guarded` | It reverts with `NoReentrantCalls` while an order is being filled | no value |

`Reentered` says that a callee changes the storage of Seaport only by calling
Seaport, to any depth. In the EVM an account's own code alone writes its storage,
and this code has no DELEGATECALL and no CALLCODE. That is an argument and no
theorem here. The slots are hashes, so that two of them
differ is a premise and not a fact of the model.

Not proved:

- that Main.lean is the Seaport of the Solidity source. That is compared: 17 tests
  give the same call to all four builds from the same state, one of them with 200
  random orders, and ask for the same answer, logs, storage and ether.
- that whoever fills an order was allowed to. The order is hashed and its signature
  is checked as in the original, but no theorem says so.
- that the offerer and the recipients get what the order says.
- that a valid order is filled. What is proved of a fill is about calls that commit,
  and says nothing of when one does.
- anything about `cancel` and `validate`, which are not here.
- Keccak-256 and ecrecover, which are parameters of the model, and gas, whose
  values are answers that the model leaves open.

## What differs from the original

Nothing in Main.lean leaves out a check or changes an algorithm for the sake of
gas. These are the differences.

In what a caller can see:

- 2^59 additional recipients or more revert with no data. The original runs out of
  gas.
- A reply of less than 32 bytes from a token, a zone, a conduit or a signer reads
  as zero. The original reads what is there and zeros after it.
- The data of a callee that reverts is always passed on. The original does so where
  the gas is enough to copy it.
- The constructor takes the hash of the creation code of a conduit as its second
  argument. The original asks the controller for it, and a constructor of Tarn
  makes no call.
- The guard is always transient. The original has a form in storage for chains
  without EIP-1153, and asks its immutable `_tstoreInitialSupport` at each use of the
  guard which one it is. That is a few dozen gas of what a fill costs less here, by
  the prices of the opcodes and not measured by itself.

What the language has no form for yet is written in another way, with the same
result:

- The items of the recipients are written by a loop for the event and by one for
  each call of the zone. The original writes them once and copies them. A list is
  not kept here across a write to storage or a reply.
- The original hashes the recipients that the offerer signed and writes the items of
  the event in one loop, and has a second loop for the items of the tips. Here one
  loop hashes and the next writes the items of all recipients. Hashing and writing in
  one loop builds too, with 19,466 bytes, but its proof needs more than the 4 GB that
  this project gives one process.
- The transfers with a conduit and those without have a loop each. The first amount
  is checked before the item of the NFT is sent, since the original checks it before
  it sends what it has gathered.
- `prepareBasicFulfillment` asks for `total < 2^59` before the loop over the signed
  recipients. The two checks before it say so already: `count` is at least `total`
  and below 2^59. The line is there because the compiler does not yet carry that
  bound from `count` to `total`. No call reverts for it.
- `BadSignatureV(uint8)` is written with its selector: `error!` has no type of
  eight bits.
- The two names of `fulfillBasicOrder` read the struct from the calldata by its
  places, as the original does, and ask by themselves for the size that solc asks
  for. Their one body is compiled twice, which costs size alone.

`tx_dispatch` stands under `set_option maxRecDepth 64000`. This is a limit of Lean's
elaborator: no theorem names it and the kernel does not see it.

## Reproduce

`make check` builds, proves and compares the storage with its lock. It needs no
network. `make fetch` takes the 45 files of the original that the builds read, and
its licence, at three commits, and compares each with
[upstream.sha256](reference/upstream.sha256). None of these files is in this
repository. [P1.sol](reference/P1.sol) is, and it repeats the bodies of the methods
that it keeps, `_name()` of `Seaport.sol` among them.
`make reference` builds them with solc 0.8.24 and 0.8.34. `make compare` then runs
all builds and fails where a figure here is another. `make audit` is `check`,
`tarn audit`, `tarn audit --claim` with `--strict-axioms` for each theorem of
Spec.lean, and a fresh replay of that file.

Measured on an Apple laptop with one thread of Lean, each with the memory of its
largest process: `tarn build` took 21 minutes and 3.7 GB, with the proof in three
modules, `tarn audit` 12 minutes and 3.4 GB, each of the six claims 12 to 13 minutes
and at most 3.8 GB, since the project is compiled again for each, and the replay of
Spec.lean 10 minutes and 3.8 GB. `make audit` is two hours in all, as the sum of its
steps.


| Proved file, as text | SHA-256 |
| --- | --- |
| out/Witness.hex | `50d1e7335aafbf5eebbe3a379d936fbdcd1c0075183cd0380dc510da99ce2855` |
| out/Creation.hex | `5dd8ecea1ed6c7acced81c6b947dbf5a7923065d4ede74694e51b0984087e453` |
