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

## In the order of the build

From 14 methods on a build finds each by halves of the selectors, whatever the
order of the list ([ask.rs](../../src/project/ask.rs)). Here that is 15 forks
with leaves of two. Gas of one call each in revm under Osaka, with 21,000 and
the calldata and before refunds, beside a code that asks in the order of the
list. Both runtimes gave the same answer to each:

| Method | Ends | In the order of the list | By halves |
| --- | --- | ---: | ---: |
| `supply` | ok | 23,255 | 23,347 (+92) |
| `sharesOf` | ok | 23,727 | 23,793 (+66) |
| `raiseCap` | ok | 28,509 | 28,555 (+46) |
| `lowerFloor` | ok | 28,531 | 28,573 (+42) |
| `transfer` | ok | 33,747 | 33,749 (+2) |
| `approve` | ok | 28,705 | 28,708 (+3) |
| `withdraw` | ok | 33,372 | 33,331 (-41) |
| `sum` | ok | 22,910 | 22,910 |
| `creditOf` | ok | 23,881 | 23,795 (-86) |
| `allowance` | ok | 24,352 | 24,243 (-109) |
| `setFee` | ok | 32,915 | 32,784 (-131) |
| `spend` | reverts | 27,954 | 27,803 (-151) |
| `mint` | ok | 36,002 | 35,828 (-174) |
| `transferFrom` | ok | 39,500 | 39,322 (-178) |
| `deposit` | ok | 28,114 | 27,895 (-219) |
| `creditAll` | ok | 36,020 | 35,794 (-226) |
| `votesOf` | ok | 24,057 | 23,813 (-244) |
| `quota` | ok | 23,629 | 23,362 (-267) |
| `raiseQuota` | ok | 32,284 | 31,979 (-305) |
| `setDelay` | ok | 30,343 | 30,015 (-328) |
| `vote` | ok | 30,821 | 30,483 (-338) |
| `stake` | ok | 33,626 | 33,253 (-373) |
| `pay` | ok | 63,674 | 63,298 (-376) |
| `voteAll` | ok | 38,332 | 37,921 (-411) |
| `stakeOf` | ok | 24,233 | 23,813 (-420) |
| `limits` | ok | 28,032 | 27,590 (-442) |
| `setRate` | ok | 31,173 | 30,710 (-463) |
| `refund` | ok | 30,353 | 29,849 (-504) |
| `burn` | ok | 36,358 | 35,849 (-509) |
| `unstake` | ok | 33,799 | 33,267 (-532) |
| `ask` | reverts | 25,026 | 24,473 (-553) |
| `count` | ok | 31,961 | 31,392 (-569) |
| none, `0x00000001` | reverts | 21,765 | 21,192 (-573) |
| none, `0x7fffffff` | reverts | 21,801 | 21,226 (-575) |
| none, `0xffffffff` | reverts | 21,801 | 21,224 (-577) |

The first six of the list pay up to 92 more: in order they meet few tests, and
the comparisons are more than those. From the ninth on each costs less, and a
selector of no method saves the most, where 32 tests become a few. A method
that is called more than the others has a weight in `Tarn.toml` for that, and
is asked for before the first comparison.

The runtime grows from 3,372 to 3,537 bytes. Those 165 bytes cost 33,000 gas
once under Osaka and 252,450 under Glamsterdam. Over calls spread evenly over
the methods the mean call saves 241 gas, so they are paid back after 138 calls
under Osaka and 1,050 under Glamsterdam. [tests/hybrid](../hybrid/README.md) is
the smaller table that `make check` runs in revm.

These figures are from before a method tested that its array has fewer than 2^64
elements, which either order pays alike. The runtime has 3,574 bytes with it.
