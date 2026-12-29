# Structs and lists in an answer

What the contract of [Main.lean](formal/Main.lean) calls answers with more than a
word. `generateOrder` is the method that Seaport calls on a contract that offers
items: it returns two lists of structs. The contract is made for the reads and is of
no use otherwise.

| Method | Reads |
| --- | --- |
| `generate` | Two lists of structs, each word of them, into one list of words that two loops write and an event takes |
| `attempt` | How long both lists are, through `tryCall`, or how many bytes the call reverted with |
| `quote` | A struct with a list of structs, `bytes`, a struct of words, a signed word and a flag. The list is summed |
| `recipient` | One word of a struct of words |
| `digest` | A list of words, which is hashed |
| `reserves` | Four words of four types |
| `each` | One word, of a call in each turn of a loop that writes a list |

A part is tested when it is read: `quote` does not look at the kind and the token of
an item, and `attempt` at no item.

A list, a struct or `bytes` of a reply cannot be passed to an `event!` or to another
call yet. `generate` writes the words in a loop and hands the list to `logBytes`.

[Statements.lean](formal/Statements.lean) proves the runtime for every calldata and
every reply. It says what is read as `ReplyPlace` in
[Place](../../formal/Tarn/Tx/Place.lean) has it. That these are the values that
Solidity encoded is in no theorem: the tests compare them.
[Negative.lean](formal/Negative.lean) changes an offset, a size or a bound in the
runtime, and the check refuses each.

`make check` runs the methods in revm ([test](../../evmrun/tests/replies.rs)) beside a
reader of its own: answers of several lengths, answers that end early, an offset, a
length or a word that is none, places that solc would not choose, and 1,500 random
ones, most with a word changed. [tests/foundry](../foundry/README.md) compares each
method with the same one in Solidity, for answers that solc encodes and for
`generate` with each word of one changed.
