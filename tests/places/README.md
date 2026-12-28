# Structs with lists in them, and lists of those

The structs of [Main.lean](formal/Main.lean) are those of an exchange of orders.
`OrderComponents` has a list of structs, a list of numbers, a struct and words,
and `Order` has one of these and a signature of any length. A method takes such
an argument as a `Place`, and each member is read where the method asks for it.

| Method | Reads |
| --- | --- |
| `cancel` | Two words and the salt of each order in a list |
| `validate` | The hash of the `bytes` of each order in a list |
| `offered` | One word of each item of each order: a loop in a loop |
| `itemAt` | A struct of words, a nested struct and a number, each an argument |
| `terms` | A struct within a struct, a flag, a signed number and an element |

[Statements.lean](formal/Statements.lean) proves the runtime for every calldata,
and that the table of the entry has the types of the two structs. It also has
`encodedCall`, for calls as Solidity encodes them. What the parts of such a call
are is a theorem of the library, `Place.member_ok` and those beside it in
[AbiPlace](../../formal/Tarn/Proof/AbiPlace.lean). Neither says that a caller
gets the answer of a decoder of solc for calldata of another form.

`make check` runs the runtime in revm ([test](../../evmrun/tests/places.rs)):
calls as Solidity encodes them, offsets and lengths that lead out of the
calldata, calldata that ends too early, words that are no value of their type,
500 random lists, and an index past the end.
[tests/foundry](../foundry/README.md) calls it from Solidity through the exported
`IPlaces.sol`, so that solc encodes the structs.
[Negative.lean](formal/Negative.lean) has changed codes that the checker refuses.
