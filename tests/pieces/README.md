# Bytes put together from pieces

The names are those of Safe's methods. The order, the storage and the checks
around them are of no contract, and nothing here says that they do what Safe
does.

| Method | What it needs |
| --- | --- |
| `encodeTransactionData`, `transactionHash` | 0x1901 before two words: 66 bytes |
| the fallback | the calldata and then the 20 bytes of the caller, as a call's input |
| `execute` | what a call returned, as `bytes` after a `bool` |
| `simulateAndRevert` | the same behind two words, in a revert |
| `relayed` | the reply of one call as the input of the next |
| `getStorageAt` | the words that a loop wrote, as `bytes` |
| `getModulesPaginated` | a list whose loop stops early, with a word that is known after it |
| `marked` in [marked](marked) | such a loop in one side of an `if` and pieces that the other side logs |
| `check` in [crowded](crowded) | a loop with more words than a DUP reaches, and a call in it whose data has any length |
| `mixed` in [kept](kept) | 18 words that each turn of a loop reads while it writes a list |
| `four`, `order`, `pressed` in [words](words) | hashes of 4 and 12 words, a digest of 66 bytes, and 18 words that are read again after a hash |

`bytesOf n x` is the last `n` bytes of a word. It may stand between other
pieces, so what follows need not start at a whole word. `replyBytes r` is what a
call returned. Its length is read and bounded before that:

```lean
let n ← replySize r.2
Core.req (decide (n < 2^64)) []
```

A turn of the loops here adds one word or leaves with `break` before it does.
[tests/stacked](../stacked/README.md) has turns that add more, or none.

The project builds with the default settings. `marked` is one of its own, with
`join_after = 0` in its [Tarn.toml](marked/Tarn.toml). That makes a join of each
`if`, however little follows it. Without a join the sides are checked as two
methods, where the bound on `n` is not known.

`crowded` is one of its own because no layout of it is found by the schedules that
are tried first. While bytes of any length are put together a word can lie only
below them, and there is no room. The schedule that keeps the fewest words at a
time does without, and `make check` asks the log for it.

No schedule does for `kept`: each turn reads 18 words, and a SWAP reaches 16. The source has its list at byte 0. The build moves it to byte
256 and keeps six words below, and `make check` asks the log for that too. The
theorem is about the source as it is written.

A hash of bytes whose number the source fixes is no buffer: it is a node of the
graph, and words may stay in memory across it. `words` has those, and `pressed`
has no layout without that.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of
any length and every answer of the accounts called. That the bytes are what
Solidity's `abi.encode` gives is tested and not proved.
[Negative.lean](formal/Negative.lean) and those of [marked](marked/formal/Negative.lean),
[words](words/formal/Negative.lean) and [kept](kept/formal/Negative.lean) have
changes of one place in the runtime or in what is claimed of it, and the check
refuses them. `make check` also runs the five runtimes in revm
([test](../../evmrun/tests/pieces.rs)). What no rule covers is in
[Test/Tx/Written](../../formal/Test/Tx/Written.lean), with the message of each.
