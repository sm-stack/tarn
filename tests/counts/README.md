# Lists whose count is made from a length

A loop that writes a list or a table needs a count that is known to be small.
No method here compares it with a number: the check works it out
([Bounds](../../formal/Tarn/Tx/Bounds.lean)). The names are of no contract.

| Method | Turns of a loop | From |
| --- | --- | --- |
| `twice` | `2^(256 - clz (2 * n))`, the slots of a hash table | `clz`, `sub`, `shl` |
| `groups` | `(n + 2) / 3` | `add`, `div` |
| `joined` | `n + m`, and `3 * n` | `add`, `mul` |
| `bits` | `x & 63`, `x >> 250` and `x % 10` of any word `x` | `and`, `shr`, `mod` |
| `part` | in a turn a word that is tested against `n`, and `n - 2` after a test that `n` is no less than 2 | tests, `sub` |
| `halves` | in a turn `n >> 1` | `shr` |
| `masked` | `y & 0xffffffff` with `y <= x & 0xffffffff`, where the code has no mask of `y` | a test before the list |
| `supplied` | `y` with `y <= x & 0xffffffff` | a test before the list |
| `between` | `x` with `x <= y` and `y < z >> 224` | two tests, one after the other |

`n` and `m` are lengths of arguments, which the decoder keeps below 2^64, and
`x`, `y` and `z` any words. A test of one word against another counts where it
came out true, before the list as in a turn.
[count.rs](../../src/project/count.rs) has the same loops without such a test, or
with one that says nothing of the count, which `tarn build` refuses.

[Statements.lean](formal/Statements.lean) proves the runtime for calldata of any
length. It says nothing of gas, and nothing of what the source computes: that
`twice` finds a word that is there twice is tested and not proved.
[Negative.lean](formal/Negative.lean) has changes of one place in the runtime,
which the check refuses. `make check` also runs the runtime in revm
([test](../../evmrun/tests/counts.rs)). [Test/Tx/Bounds](../../formal/Test/Tx/Bounds.lean)
has the edges of each rule.
