# Testing: the rules no artifact takes, the cost check, what rests on one example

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

- That agreement is checked on every call run, not on the dearest alone.
  `adder lean` writes `<name>.gas` beside each code: `gas <n>` for the
  costlier path with one turn of each loop; `memory <n>` for what of it
  memory costs, up to the highest byte the code touches; `turn <offset>
  <n>` for each loop whose count is an input (the JUMPI that ends a
  turn, and a turn's gas); and a line for each jump where a call may
  leave the costlier path (`Mark` in `structured.rs`): `side <offset> <n>
  <m>` for the JUMPI of a branch, what a call costs less where it is
  taken and where it is not; `ways <offset> <place>:<n> ...` for a JUMP
  by a table, the same for each place it leads to; `revert <offset> <n>
  <m>` for the JUMPI of a requirement, the gas of the costlier path up
  to it and with it, and of the revert's own code.
- `evmrun diff` holds each call of its second code to that file where
  one lies beside it, so no input of a `diff` is left out: a call that
  returns must cost the costlier path less what its sides and ways say,
  with one turn counted for each time a loop is entered; every turn of
  a loop, a call's first among them, must cost a turn; a call that
  reverts must have cost, up to its requirement, what the model says,
  and then the revert's figure. What a step pays for memory is taken
  out of each (revm gives memory's length after every step), and what
  a call pays for memory may not pass the model's.
- `evmrun cost`, each directory's `make cost`, asks the rest, and
  depends on `diff`: some call that returns takes the costlier path
  (the target names inputs that do where those of `diff` do not), each
  loop is taken a turn, and the most a call pays for memory is the
  model's. `path:any` says no call can be made to take the costlier
  path: the leanSPHINCS verifier's has three steps left in every chain
  of every layer, and the encodings are hashes; its 5,038 calls are
  each held to the way they took (16 ways at its four jumps by a
  table, all taken; 8 requirements).
- Not compared: the memory a revert's data pays for; a contract of
  several functions, which has no such file; a code behind a Solidity
  contract that calls it (the same inputs are run on it directly); and
  an EXP, which the model prices at an exponent of one byte and the
  check counts so whatever its exponent (each further byte is 50 gas).
  That every way is taken is not asked either: `cost` prints how many
  were not.
- What it found. When `cost` was added, on the dearest call alone: a
  kernel that returns nothing ends in two PUSH0, 4 gas, and was priced
  at 5. When every call was held to the model (the sides, the ways and
  the reverts, in all the directories' inputs): no error of the model.
  The figures a choice leans on (`Join.costs`, `paths`) were right, so
  no artifact changed by a byte.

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

## What rests on one example

Looked at on 2026-12-07, not to remove anything: for each feature and
rule, the examples (of nine) and tests whose artifacts use it. From
the rules the generated files name, the steps of each `.plan`, the
operations of each kernel of words (`.ir`) and what each build's
report says it kept. The rules inside a segment's check (`cstore`,
`cbytes`, `ccall`) are not named by an artifact: their users are those
of the operation that needs them.

| Feature or rule | Examples | Tests |
|---|---|---|
| bytes of a word (`byte`) | 1: `sphincs` | none |
| a hash of bytes of words (`keccakOf`, `cbytes`) | 1: `sphincs` | `hash` (pieces of the same verifier), `control` (`land*`) |
| two parts a bit puts in order, in such a hash (`HashPair`) | 1: `sphincs` | `hash` (the same verifier's) |
| results written where a hash takes them (`seg_at`, `call_in`) | 1: `sphincs` | `control` (`land*`, `tower`) |
| a jump by a table (`ways_at`) | 1: `sphincs` | `control` (`landWays`); `ways_sound` and `ways_in` in tests alone |
| operations late, and parts stored before the first branch | 1: `sphincs` | `control` (`landWays`, the first alone) |
| a hash's stores as each value is made | 1: `sphincs` | `hash` (`climb`, `climb8`), `control` (`two-hashes`, 3 gas) |
| a cost check with no call on the costlier path (`path:any`) | 1: `sphincs` | none |
| a source's order chosen for gas (`forsLevel`) | none since 2026-12-07: the line reads as the scheme does, and the 504 gas it gave are the optimizer's defect (`layout.md`) | none |
| a hash of whole words (`keccak`, `ccall`) | 1: `merkle` | `control` (`hash-rounds`, `two-hashes`) |
| a word stored where a bit says, for that hash (`HashAt`, `cstore`) | 1: `merkle` | none |
| signed operations, DIV, EXP | 1: `math` (`ints`) | none |
| a build from a second graph, with its certificate (`--hint`) | 1: `poseidon` | none |
| no copy of a last read, at the limit every kernel has | 1: `sphincs` | `hash` (`climb8`, 1 gas) |
| the same with `--again 50` | 3: `sphincs`, `poseidon`, `poseidon2` | |
| a table's entry by the turns left (`pick`) | none | `control` (three) |
| bytes kept in memory across a loop's head | none | `hash` (`climb`) |
| a branch, a loop, a jump by a table in a function (`forkVal_in`, `loop_in`, `under_in`, `ways_in`) | none | `control` |
| copies nothing reads dropped where no arrangement is in reach | none kept: two builds take it and lose | none |
| functions (`call_to`, `seg_in`) | 2: `poseidon2`, `sphincs` | `control` |
| loops (`loop_sound`, `loop_to`) | 2: `calldata`, `merkle` | `control`, `hash` |
| a loop several turns at a time, kept | 2: `calldata`, `merkle` | none kept (`climb` as written) |
| sums at once, kept | 2: `calldata`, `merkle` | `hash` (`climb8`) |
| swaps to any depth, kept | 3: `algebra`, `babyjubjub`, `math` | none |
| a calldata word at a computed offset | 3: `calldata`, `merkle`, `sphincs` | `hash` |
| a branch by a JUMPI (`FORK`) | 3: `babyjubjub`, `math`, `poseidon2` | `control` |
| a contract's dispatch | 3: `algebra`, `babyjubjub`, `starknet` | none |
| the Rust check of a straight line (`last_sound`) | 3: `algebra`, `poseidon`, `starknet` | `straight` |
| requirements | 7 | `control` |

So nine rows rest on the verifier alone among the examples, and where
a test shares one it is a piece of the same verifier or a kernel
written for the rule. Four rest on one other example each, and four
are used by tests alone or by no build that is kept. By the rule that an
optimizer change needs a better artifact outside the example behind
it: the early stores have one, a test's, by 3 gas; the second build
has two examples, each by its own limit.
