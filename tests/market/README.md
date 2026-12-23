# Structs in the ABI and in storage

A lending contract's markets, named by the hash of a struct, with the structs
and mappings of Morpho Blue. Nothing else of that contract is here: no token
moves, no interest accrues and no one borrows.

**In the ABI.** [Main.lean](formal/Main.lean) declares `MarketParams` with
`abi_struct!`, takes it as an argument, hashes it as
`keccak256(abi.encode(marketParams))`, and writes it to an event and an error.
`Bytes32` is a mapping key, a storage field, an argument and an indexed
parameter. The selectors of `createMarket`, `market` and `position` and the
topics of `CreateMarket` and `Supply` are those of Morpho Blue. Its `supply` has
one more argument than the one here. The table of `tx_dispatch` has the five
members one after another. `Verified.encodeCall_supply`, which
`tx_encoded_call` makes, says that Solidity's encoding of the struct is the same
bytes, so `Verified.encodedCall` covers a call written in Solidity.

**In storage.** `Market` and `Position` are declared with `struct!` and lie in
the mappings at slots 3 and 2, as in Morpho Blue. `supply` hashes once for each
struct and writes the two totals, which share a slot, with one SSTORE.
[storage.lock.json](storage.lock.json) lists the slot, the first bit and the
width of each field.
[Negative.lean](formal/Negative.lean) has declarations that move one, and the
lock takes none of them. [Spec.lean](formal/Spec.lean) proves what
`supplyCollateral` leaves as it was: the other field of the slot, the other
slot of the struct and the market. That the slots of two structs differ is a
hypothesis there, since the hash is a parameter of the model.

**Calls.** `interface!` declares the supplier that is called back with its
`bytes`, an oracle (`view`) and a rate model that takes the struct and may
fail (`tryCall`).

`make check` runs the code in revm ([test](../../evmrun/tests/market.rs)): the
hash, the logs and the errors byte for byte, every field at Solidity's place
before and after a write, the callback of a supplier that takes it and of one
that reverts, answers that are too short, and an address with a dirty upper bit
in each member. [tests/foundry](../foundry/README.md) calls it from Solidity
through the exported interface, and lets solc's own getters read what it wrote.
