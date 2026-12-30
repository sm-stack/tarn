# Lists whose count is made from a length

A loop that writes a list or a table needs a count that is known to be small.
No method here has a test for that: the check works it out
([Bounds](../../formal/Tarn/Tx/Bounds.lean)). The names are of no contract.

| Method | Turns of a loop | From |
| --- | --- | --- |
| `twice` | `2^(256 - clz (2 * n))`, the slots of a hash table | `clz`, `sub`, `shl` |
| `groups` | `(n + 2) / 3` | `add`, `div` |
| `joined` | `n + m`, and `3 * n` | `add`, `mul` |
| `bits` | `x & 63`, `x >> 250` and `x % 10` of any word `x` | `and`, `shr`, `mod` |
| `part` | in a turn a word that is tested against `n`, and `n - 2` after a test that `n` is no less than 2 | tests, `sub` |
| `halves` | in a turn `n >> 1` | `shr` |

`n` and `m` are lengths of arguments, which the decoder keeps below 2^64. A test
of one word against another counts in a turn, as in `part`, and not before the
list is open.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length. It says nothing of gas, and nothing of what the source computes: that
`twice` finds a word that is there twice is tested and not proved.
[Negative.lean](formal/Negative.lean) has changes of one place in the runtime,
which the check refuses. `make check` also runs the runtime in revm
([test](../../evmrun/tests/counts.rs)). [Test/Tx/Bounds](../../formal/Test/Tx/Bounds.lean)
has the edges of each rule.
