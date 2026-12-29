# Lists that are open while another loop runs

The names are of no contract.

| Method | What it needs |
| --- | --- |
| `observe` | a binary search over storage in each turn, with a `break`, and an error after it |
| `both` | two arrays in one answer: a second loop goes on with the list of the first |
| `chunks` | four words a turn, put by a loop in it |
| `orders` | two lists of the turn, each hashed, while the list of all turns lies open, and two loops that add to that one |
| `deep` | three loops, of which the innermost calls, adds to the list and starts it again |
| `two` | two lists, a loop in the turn that adds to the upper one, and loops after the turns that add to the lower one or to none |
| `more` | a loop that goes on with the list on one way of an `if` |
| `chain` | a list of each turn, hashed there, in a loop that writes no list itself |

A loop in the turn of one that writes a list either leaves it as it is or carries
where it ends, as the loop around does. The proof has to know that all turns
together stay inside of what memory can have, so the count of a loop that adds
in a turn has to be small on the way to it. The length of an array is.

A list of the turn itself lies right behind what the list around it has so far,
and is gone when the turn ends. So it has to be hashed, logged or sent before.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length and every answer of the accounts called. It says nothing of gas.
[Negative.lean](formal/Negative.lean) has changes of one place in the runtime,
which the check refuses, and [Parts.lean](Parts.lean) checks the witness as that
of a large entry is, with each list in parts. `make check` also runs the runtime
in revm ([test](../../evmrun/tests/lists.rs)) against bytes put together there.
What no rule covers is in [Test/Tx/Written](../../formal/Test/Tx/Written.lean), with the
message of each.
