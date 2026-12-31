# Paths that meet again

What follows an `if` runs after either side. The reader writes it once for
each side, as if the source had, and the code then has it as often. Where that
repeats many steps it compiles one copy, and both sides jump there with the
words that differ: a join.

`join_after` in [Tarn.toml](Tarn.toml) says how many steps may be repeated in
a method before its joins are kept. It is 0 here, so each `if` below has one.
Without the key it is 256, and none of these methods is large enough.

| Method | What meets |
| --- | --- |
| `mark` | no word, and storage that each side leaves differently |
| `most` | one word, and a side with nothing to do |
| `pair` | two words, and a side that can revert |
| `pay` | a side that calls, and storage read after it |
| `ask` | one word, with a reply from before the `if` |
| `deep` | a join in a side of another, a side that returns, a `Bool` |
| `around` | a join in the turn of a loop and one after it |
| `side` | a side with a loop |
| `minus` | a signed word |

[The test in revm](../../evmrun/tests/join.rs) runs six of them beside the same
methods in Rust, on 144 pairs of words each, and compares the result and all of
storage. It runs `turns` on 400 calls in the same way.
[Negative.lean](formal/Negative.lean) changes what an arm does last and what the
witness says of the join. [Parts.lean](Parts.lean) checks the same witness in
parts, as one of a [large entry](../../formal/Tarn/Tx/DESIGN.md#a-large-entry).

First records the jobs, Second checks the first bin and Statements checks
the rest and states the claim. That is a test of the library, and `tarn audit` replays the
three one by one. A contract has no such modules. [Resumed.lean](Resumed.lean)
has what is refused of an earlier one.

## What a join costs

The gas of a call here and with the key left out, where the optimizer has what
follows twice. Measured with `evmrun` under Osaka, on seven pairs of arguments
a method and both flags of `minus`. The runtime has 934 B and 1,096 B.

| Method | More gas here | Where |
| --- | --- | --- |
| `mark` | 6, 94 | 94 where the slot read after the `if` was just written in that side |
| `most` | 0, 6 | |
| `pair` | 1, 6 | |
| `deep` | -4, 30, 34, 40 | three `if`s on the way, two of them with 30 |
| `around` | 12, 46, 52 | five `if`s on the way |
| `side` | -9, 12 | |
| `minus` | -7, 4 | |

## More words than a SWAP reaches

`walk` in [turns](turns/src/Main.lean) has a loop with eight `if`s one after
another. It keeps 25 words, and a turn reads each of them. A SWAP reaches 17, so
no order of the stack is enough. Only the stretches between two jumps that need
it store a few words and load them again. The two words of the call are loaded
where they are read, and the words that a turn changes lie on top
([layout](../../docs/design/layout.md#stack-search)).

With all of the words in memory at each of the joins the runtime had 1,347 B. It
has 873 B. On 2,802 calls with random words in storage, each call that returns
costs 763 to 2,971 gas less. Of 198 that revert for an overflow 38 cost more, by up
to 159 gas.

**Limits.** The words that meet are of the types a loop can carry. Where what
follows reads a reply from before a side with a call, it is repeated for each
side, whatever `join_after` is. A path that calls and then reads the older
reply is refused, with a join and without: read the word before the `if`.
At a join nothing is known of memory, so what follows stores the words it
needs again.
