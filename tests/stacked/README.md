# Lists that lie open while a turn does other things

The names are of no contract.

| Method | What it needs |
| --- | --- |
| `received` | five words a turn behind two that come before the loop |
| `twice` | one list for a log and two calls, whose words are computed once |
| `executed` | six words a turn, words behind the list, and an error with an argument in a turn |
| `since` | a turn that starts the list anew |
| `digest` | a hash of fixed words in a turn, and the hash of those hashes |
| `asked` | a call, a STATICCALL, a revert with its reply and a log in a turn |
| `mixed` | turns that add no word, one or two, and one that adds two and leaves |
| `behind` | bytes of the calldata behind the words of a loop |
| `either` | a list for a second call where the first one failed, and a whole reply as the answer |
| `noted` | a hash, a call and a log of bytes of any length in a turn |
| `answered` | a reply to the bytes of a list that is read only where it is long enough |
| `changed` | a word that one way of an `if` changes after the list has gone |

Where each turn adds one word, and one that leaves adds none, the index says
where the list ends. Elsewhere the loop carries the end as a word of its own.
What a turn hashes, sends, logs or reverts with is put together behind the list,
which stays where it is. So does the list when a log or a call takes it and more
is to come.

A list has no length in the graph where turns add different numbers of words.
The source counts them in a variable:

```lean
returnBytes (wordsBytes [32, count.val] ++ wordsBytes out)
```

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length and every answer of the accounts called. It says nothing of gas.
[Negative.lean](formal/Negative.lean) has changes of one place in the runtime,
which the check refuses. `make check` also runs the runtime in revm
([test](../../evmrun/tests/stacked.rs)) against bytes put together there. What no
rule covers is in [Test/Tx/Written](../../formal/Test/Tx/Written.lean), with the
message of each.
