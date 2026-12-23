# A table of 32 methods

What a wide contract costs to check. Each row of `tx_dispatch` in
[Main.lean](formal/Main.lean) has two views, two setters with checked
arithmetic, two methods with a mapping and an event, a call of unknown code
and a loop, so the first row or two are the same mix with 8 or 16 methods.

[Statements.lean](formal/Statements.lean) gives `tx_segments` no names: the
arms are called after the methods, and those after a call `deposit1`,
`deposit2` and so on. [Negative.lean](formal/Negative.lean) has a changed
index, a changed arm and a changed certificate that each check refuses, and
two entries whose arms have no names.

`make check` is part of the repository's `make check` and of nothing smaller.
`make scale` measures the stages. No call of this contract is compared with
another compiler's code, and its runtime is not run in revm: the theorem is
all that is claimed of it.

Seconds and peak memory of one process, one after another with
`LEAN_NUM_THREADS=1` on an Apple laptop. The first number of a pair is from
before the checks were cut ([design](../../formal/Tarn/Tx/DESIGN.md#the-size-of-a-table)):

| Stage | 8 methods | 16 methods | 32 methods |
| --- | --- | --- | --- |
| `Main` | 4 s, 4 s | 8 s, 4 s | 22 s, 7 s |
| its peak | 1,571 MB, 1,428 MB | 2,326 MB, 1,640 MB | 2,906 MB, 1,856 MB |
| `Statements` | 8 s, 7 s | 31 s, 17 s | 99 s, 44 s |
| its peak | 2,062 MB, 2,060 MB | 2,599 MB, 2,529 MB | 3,862 MB, 3,174 MB |
| `tarn build` | 13 s, 14 s | 118 s, 112 s | 102 s, 100 s |

`tarn build` is the layout search of the optimizer, which nothing here
changed. It tries more layouts from 16 methods on.
