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

[The test in revm](../../evmrun/tests/join.rs) runs six of them beside the same
methods in Rust, on 144 pairs of words each, and compares the result and all of
storage. [Negative.lean](formal/Negative.lean) changes what an arm does last
and what the witness says of the join.

## What a join costs

The gas of a call here and with the key left out, where the optimizer has what
follows twice. Measured with `evmrun` under Osaka, on six pairs of arguments a
method. The runtime has 823 B and 987 B.

| Method | More gas here | Where |
| --- | --- | --- |
| `mark` | 6, 94 | 94 where the slot read after the `if` was just written in that side |
| `most` | 0, 6 | |
| `pair` | 1, 6 | |
| `deep` | -4, 30, 40 | three `if`s on the way, two of them with 30 |
| `around` | 6, 12, 52 | five `if`s on the way |
| `side` | -21, 4 | |

**Limits.** The words that meet are of the types a loop can carry. After a
side with a call no earlier reply can be read: the reader refuses the source.
At a join nothing is known of memory, so what follows stores the words it
needs again.
