# Loops whose turns write two lists

The names are of no contract.

| Method | What it needs |
| --- | --- |
| `both` | two words a turn in one list and one in the other, each for a log of its own |
| `swapped` | the second list handed over first, a hash in a turn, and words before each list |
| `mixed` | turns that add to one list, to both or to none, one that starts the upper list anew and one that leaves |
| `asked` | an error, a call with the upper list, a STATICCALL and a log in a turn |
| `after` | a hash of one list, a log of the other, and two ways that meet after them |
| `answered` | a log of one list, a call with the other, and a reply that is read only where it is long enough |
| `changed` | a log of each list and a word that one way of an `if` changes |

The list that is handed over last lies under the other. A turn adds at most a
number of bytes to it that the source fixes, so the upper list starts that many
bytes for each turn after the lower one, and the lower one stays where it is.
The loop carries where both end. A turn may start the upper list anew and hand
it over. To the lower one it only adds words, and nothing takes that before the
upper list has gone for the last time.

Memory costs what the room does, whether the lower list fills it or not. A
source that has the choice hands over last the list with fewer words a turn.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length and every answer of the accounts called. It says nothing of gas.
[Negative.lean](formal/Negative.lean) has changes of one place in the runtime,
which the check refuses. `make check` also runs the runtime in revm
([test](../../evmrun/tests/pair.rs)) against bytes put together there. What no
rule covers is in [Test/Tx/Written](../../formal/Test/Tx/Written.lean), with the
message of each.
