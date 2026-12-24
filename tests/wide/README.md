# A table of 32 methods

What a wide contract costs to check. Each row of `tx_dispatch` in
[Main.lean](formal/Main.lean) has two views, two setters with checked
arithmetic, two methods with a mapping and an event, a call of unknown code
and a loop, so the first row or two are the same mix with 8 or 16 methods.

[Statements.lean](formal/Statements.lean) gives `tx_segments` no names: the
blocks are called after the methods, and those after a call `deposit1`,
`deposit2` and so on. [Negative.lean](formal/Negative.lean) has a changed
index, a changed arm and a changed certificate that each check refuses, and
two entries whose blocks have no names.

`make check` is part of the repository's `make check` and of nothing smaller.
`make scale` measures the stages. No call of this contract is compared with
another compiler's code, and no check runs it in revm: the theorem is all that
is claimed of it.

Seconds and peak memory of one process, one after another with
`LEAN_NUM_THREADS=1` on an Apple laptop. The first number of a pair is from
before the checks were cut ([design](../../formal/Tarn/Tx/DESIGN.md#the-size-of-a-table)):

| Stage | 8 methods | 16 methods | 32 methods |
| --- | --- | --- | --- |
| `Main` | 4 s, 4 s | 8 s, 4 s | 22 s, 7 s |
| its peak | 1,571 MB, 1,428 MB | 2,326 MB, 1,640 MB | 2,906 MB, 1,856 MB |
| `Statements` | 8 s, 7 s | 31 s, 17 s | 99 s, 44 s |
| its peak | 2,062 MB, 2,060 MB | 2,599 MB, 2,529 MB | 3,862 MB, 3,174 MB |
| `tarn build --no-verify` | 13 s, 14 s | 118 s, 112 s | 102 s, 100 s |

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
| `tarn build --proof-only`, with `Statements` built | 3 s, 2 s | 3 s, 2 s | 3 s, 2 s |
| its peak | 3,758 MB, 1,803 MB | 3,751 MB, 1,806 MB | 3,746 MB, 1,810 MB |
| `tarn audit` | 81 s, 88 s | 92 s, 102 s | 120 s, 134 s |
| its peak | 3,742 MB, 2,172 MB | 3,743 MB, 2,611 MB | 3,756 MB, 3,129 MB |

The peak of `tarn build --proof-only` does not grow with the table: it is that of loading
the import closure. That of `tarn audit` is now the fresh replay of the proofs,
which does grow. Its times are one run each, the second with other work on the
machine, and say nothing of the change. Where `Statements` has to be built
first, its peak above is that of the whole. A MB here is 2^20 bytes. The peaks
of the first table are samples, one a second. For `Statements` at 32 methods
`time -l` gives 3,347,922,944 bytes, which is 3,193 MB or 3.35 GB, where the
samples had 3,174 MB.

## A hybrid table

The same 32 methods with `hybrid 4` after the list, which asks for the first
four in order and finds the other 28 by halves of their selectors. Gas of one
call each in revm under Osaka, with 21,000 and the calldata and before
refunds, in the order of the list. Both runtimes gave the same answer to each:

| Method | Ends | In order | `hybrid 4` |
| --- | --- | ---: | ---: |
| `supply` | ok | 23,255 | 23,255 |
| `sharesOf` | ok | 23,499 | 23,499 |
| `raiseCap` | ok | 28,509 | 28,509 |
| `lowerFloor` | ok | 28,531 | 28,531 |
| `transfer` | ok | 33,519 | 33,586 (+67) |
| `approve` | ok | 28,477 | 28,524 (+47) |
| `withdraw` | reverts | 33,382 | 33,406 (+24) |
| `sum` | ok | 22,437 | 22,462 (+25) |
| `creditOf` | ok | 23,653 | 23,633 (-20) |
| `allowance` | ok | 23,896 | 23,874 (-22) |
| `setFee` | reverts | 27,937 | 27,894 (-43) |
| `spend` | reverts | 27,954 | 27,891 (-63) |
| `mint` | ok | 35,774 | 35,688 (-86) |
| `transferFrom` | ok | 34,244 | 34,154 (-90) |
| `deposit` | ok | 25,314 | 25,183 (-131) |
| `creditAll` | ok | 52,664 | 52,526 (-138) |
| `votesOf` | ok | 23,829 | 23,655 (-174) |
| `quota` | ok | 23,629 | 23,432 (-197) |
| `raiseQuota` | ok | 32,284 | 32,083 (-201) |
| `setDelay` | ok | 30,343 | 30,103 (-240) |
| `vote` | ok | 30,593 | 30,331 (-262) |
| `stake` | ok | 33,626 | 33,341 (-285) |
| `pay` | reverts | 60,943 | 60,654 (-289) |
| `voteAll` | ok | 54,976 | 54,653 (-323) |
| `stakeOf` | ok | 24,005 | 23,673 (-332) |
| `limits` | ok | 28,032 | 27,678 (-354) |
| `setRate` | ok | 31,173 | 30,797 (-376) |
| `refund` | ok | 30,353 | 29,937 (-416) |
| `burn` | ok | 36,130 | 35,709 (-421) |
| `unstake` | ok | 33,799 | 33,355 (-444) |
| `ask` | reverts | 25,298 | 24,833 (-465) |
| `count` | ok | 31,505 | 31,022 (-483) |
| none, `0x00000001` | reverts | 21,765 | 21,279 (-486) |
| none, `0x7fffffff` | reverts | 21,801 | 21,314 (-487) |
| none, `0xffffffff` | reverts | 21,801 | 21,312 (-489) |

The first four cost what they did. The next four cost up to 67 more: in order
they meet few tests, and the comparisons are more than those. From the ninth on
each costs less, and a selector of no method saves the most, where 32 tests
become a few. A method after the first four can lose by it, so those called
most belong in the first `k`.

The runtime grows from 3,372 to 3,477 bytes. Those 105 bytes cost 21,000 gas
once under Osaka and 160,650 under Glamsterdam.

`Statements` was built twice for each, in turn, with one thread: 58.3 s and
50.4 s in order against 52.4 s and 52.1 s, with peaks of 3,315 and 3,348
against 3,412 and 3,437 million bytes. [tests/hybrid](../hybrid/README.md) is
the smaller table that `make check` runs in revm.
