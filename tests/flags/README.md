# Flags as conditions

What `Core.req` and `if` take beside comparisons of words
([the design](../../formal/Tarn/Tx/DESIGN.md)). [Main.lean](formal/Main.lean) has a
method for each kind:

| Method | Conditions |
| --- | --- |
| `same`, `agree` | Two flags under `==`, `!=`, `=` and `≠`, one of them a comparison, a `&&` or a flag in storage, and a comparison with `true` and `false` |
| `either` | One of two flags or tests that an `if` picks, alone, inside another `if`, and below `!`, `&&`, `||` and `==` |
| `shares`, `small` | A flag that is decided before the call: an argument of a helper, and `true` or `false` in a larger test |
| `swap` | The first two kinds in a turn of a loop, with one `if` after another |

`swap` has the shapes of a swap of Uniswap V3: a limit on the side that
`zeroForOne` says, a step that stops at the limit, what `exactIn` adds up, and a
tick that changes the liquidity where it is reached. It has none of its prices. A unit
of the price costs one of the amount.

[Statements.lean](formal/Statements.lean) proves the runtime. `make check` also
runs each method in revm beside the same method in Rust
([test](../../evmrun/tests/flags.rs)): `same` and `either` with 400 inputs each, and
`swap` from 1,800 states and arguments, among them calls that revert, that reach the limit,
that use up the amount and that end after eight turns. The bytes of a revert are
compared too.

No checker rule was added for this, so there is no `Negative.lean`: a flag is a word
that the graph computes. What the reader still refuses, such as a `match` on a
flag, is in [Conditions.lean](../../formal/Test/Tx/Conditions.lean).
