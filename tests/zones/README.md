# Structs and lists in each other, written

What the contract of [Main.lean](formal/Main.lean) sends, logs and returns has
structs and lists inside each other, laid out as Solidity encodes them. The types
are those that Seaport sends to a zone and to a conduit. The contract is made for
the writer and is of no use otherwise.

| Method | Writes |
| --- | --- |
| `authorize` | A struct with two lists of structs, `bytes` and a list of words, through `interface!` |
| `execute` | A list of structs, through `interface!` |
| `file`, `count` | A struct in a struct with `bytes` behind it. `count` is a view, so it is a STATICCALL |
| `note` | An event with a struct and a list of structs |
| `wrap` | A struct that the method makes, with a struct and a list of two `bytes` in it |
| `screen` | A struct with the list of a loop, `bytes` behind that and `bytes` behind the struct |
| `batch` | A list of structs that have two lists each. The places and the lists are one list of words, which two loops write |

An argument of the first five lies in the calldata. Each word with a type of its
own is tested, the rest is copied, and every place is a new one: nothing depends on
where a list lies in the calldata.

[Statements.lean](formal/Statements.lean) proves the runtime for every calldata.
What a call sends is in that theorem as `encoded` of the arguments. That `encoded`
gives the bytes of Solidity's encoding is `encoded_eq` in
[AbiArgs](../../formal/Tarn/Proof/AbiArgs.lean), for values of every type.
No theorem says it of the words that `batch` puts together: the tests do.

`make check` compares the bytes in revm ([test](../../evmrun/tests/zones.rs)) with an
encoder of its own: each method for several lengths, zero among them, 200 random
orders and lists of batches, and calldata with one word that is no value of its
type, which reverts before the call. [tests/foundry](../foundry/README.md) compares
them with what solc encodes, and a receiver in Solidity decodes them.
[Negative.lean](formal/Negative.lean) has changed codes that the checker refuses.
