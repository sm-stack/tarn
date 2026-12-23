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

`tarn build` is the layout search of the optimizer, which those checks did not
change. It has since kept what its searches found
([design](../../formal/Tarn/Tx/DESIGN.md)), and takes 6 s, 32 s and 53 s for the
same bytes. 16 methods take more than half the time of 32: how long it takes
follows what the methods are and not how many.

The two commands on the finished project, `/usr/bin/time -l` of each. The
first number of a pair is from before the probe of `tarn` left the frontend
out:

| Command | 8 methods | 16 methods | 32 methods |
| --- | --- | --- | --- |
| `tarn verify`, with `Statements` built | 3 s, 2 s | 3 s, 2 s | 3 s, 2 s |
| its peak | 3,758 MB, 1,803 MB | 3,751 MB, 1,806 MB | 3,746 MB, 1,810 MB |
| `tarn audit`, before | 81 s | 92 s | 120 s |
| its peak, before | 3,742 MB | 3,743 MB | 3,756 MB |

The peak of `tarn verify` does not grow with the table: it is that of loading
the import closure. Where `Statements` has to be built first, its peak above
is that of the whole. A MB here is 2^20 bytes. The peaks of the first table
are samples, one a second. For `Statements` at 32 methods `time -l` gives
3,347,922,944 bytes, which is 3,193 MB or 3.35 GB, where the samples had
3,174 MB.
