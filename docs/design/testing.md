# Testing: the rules no artifact takes, and the cost check

The two long items of Testing in `CLAUDE.md`, whole: which checker rules
and tamper cases an artifact passes through, and what the check of the
cost model compares and what it does not.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## Rules, mutants and the artifacts that take them

- Test the checkers by attack: `adder mutants` and `adder inject` for the
  Rust check, `Gen.mutants` for the Lean one. A new checker rule needs a
  mutant that it refuses, and a kernel under `tests/` or `examples/` whose
  artifact passes through it: where only an example does, removing or
  rewriting the example loses the rule's one use. A tamper case proves two
  things: the mutant's instruction table is honest, and the checker
  refuses the run. Rules no artifact passes through, by the names the
  generated files use: `ways_to` and `forkVal_to` (a branch in a loop's
  body is not laid out) and `forkVal_at` (no function that writes at an
  address branches by a JUMPI). None passes through an example alone:
  `ways_at` and the tamper cases `join` and `mask`, which the
  leanSPHINCS verifier alone had, are `landWays`'s of `tests/control`
  too. `mask` can be written only where a side has no code: with code
  on every side the table's byte 0 leads to a JUMPDEST, and the code
  with a wider mask is still right.

## The cost model beside the runs

- That agreement is checked: `adder lean` writes `<name>.gas` beside each
  code, `gas <n>` for the costlier path with one turn of each loop and
  `turn <offset> <n>` for each loop whose count is an input (the JUMPI
  that ends a turn, and a turn's gas), and each example's `make cost`,
  part of its `check`, runs `evmrun cost` on the inputs of its `diff`:
  the dearest call that returns, counted as one turn of each loop, must
  cost exactly the first, and every turn after a call's first exactly
  the second. A loop's first turn in a call is not compared alone, since
  it may pay for memory. Where no call of `diff` takes the costlier
  path the target names one that does; where none can be made to, as
  for the leanSPHINCS verifier, whose costlier path has three steps left
  in every chain of every layer, there is no such check. Not compared: the other ways through (a revert, the cheaper
  side of a branch), which `Structured::paths` prices and the report
  prints; a contract of several functions, which has no such file; and
  an EXP, priced at an exponent of one byte (`ints` is run on exponents
  below 256). It found one error when it was added: a kernel that
  returns nothing ends in two PUSH0, 4 gas, and was priced at 5.

## The verifier's corrupted calls, and the tests that hold them

The leanSPHINCS verifier has no file of corrupted calls (`tamper-calls`)
since 2026-12-07. It had thirteen cases, each with the whole code's table:
1.46 MB, 74 to 75 s and 3.3 to 3.6 GB alone on an idle machine, the peak
of `make check`, which took 306 s and 3.41 GB with it and 230 s and
2.87 GB without (the peak then the verifier's artifact file). One case alone took 5.9 to 6.9 s and 2.65 GB (10 s for
the function that jumps back to its result), the imports 0.7 s and
1.34 GB. Every case is one the generator writes for a kernel of
`tests/control`, by the files it wrote on 2026-12-06:

| The verifier's case | Tests of `tests/control` that hold it |
|---|---|
| a function said to write less of memory than its code does (`region`) | `landIn`, `landThen`, `landWays`, `twoHashes` |
| a table with the bytes for two values exchanged (`table`) | `landWays`, `skipWayPlain`, `twoWaysPlain` |
| a jump by a table to places that are no JUMPDEST (`places`) | `landWays`, `skipWayPlain`, `twoWaysPlain` |
| a table read at a word said to be another node (`node`) | `landWays`, `skipWayPlain`, `twoWaysPlain` |
| a place for each value of a masked node, the mask a wider one (`mask`) | `landWays` |
| a call whose return address is no JUMPDEST (`return`) | `landIn`, `landThen`, `landWays`, `tower`, `twoHashes`, `twoPicks`, `twoWaysPlain` |
| a call with an argument in the slot of another (`argument`) | `landIn`, `landThen`, `tower`, `twoPicks` |
| a call whose result is said to be another node (`result`) | `landIn`, `landThen`, `landWays`, `tower`, `twoHashes`, `twoPicks`, `twoWaysPlain` |
| a state after a call that says the results lie 16 bytes from where they were written (`place`) | `landIn`, `landThen`, `landWays` |
| a call that gives an address below the bound the function asks (`bounds`) | `landIn`, `landThen`, `landWays` |
| a function that jumps back to its result and not to its return address (`back`) | `landIn`, `tower`, `twoHashes` |
| a call after which a write the function may have written over is still remembered (`forgotten`) | `twoHashes` |
| a join said to remember a write only one side of the branch made (`join`) | `landWays` |

The kinds a Makefile names after `tamper-calls` are those the file must
have, not a choice among them: the generator writes every case it can
for the code. The verifier's own `tamper` and `tamper-facts` files stay.
