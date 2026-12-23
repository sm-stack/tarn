# Structs in the ABI

A lending contract's markets, named by the hash of a struct.
[Main.lean](formal/Main.lean) declares `MarketParams` with `abi_struct!`, takes
it as an argument, hashes it as `keccak256(abi.encode(marketParams))`, and
writes it to an event and an error. `Bytes32` is a mapping key, a storage field,
an argument and an indexed parameter. The selector of `createMarket` and the
topic of `CreateMarket` are those of Morpho Blue. A supplier that sends `bytes`
is called back with them, as there. Nothing else of it is here.

The table of `tx_dispatch` has the five members one after another.
`Verified.supplyCall` in [Statements.lean](formal/Statements.lean) says that
Solidity's encoding of the struct is the same bytes, so `Verified.encodedCall`
covers a call written in Solidity. `make check` runs the code in revm
([test](../../evmrun/tests/market.rs)): the hash, the log and the errors byte
for byte, the callback of a supplier that takes it and of one that reverts, and
an address with a dirty upper bit in each member.
[tests/foundry](../foundry/README.md) calls it from Solidity through the
exported interface.
