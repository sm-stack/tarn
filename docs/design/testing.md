# Testing: the rules no artifact takes, the cost check, what rests on one example, functions held out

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
  generated files use: `ways_to` (a jump by a table in a loop's body is
  not laid out) and `forkVal_at` (no function that writes at an
  address branches by a JUMPI). None passes through an example alone:
  `ways_at` and the tamper cases `join` and `mask`, which the
  leanSPHINCS verifier alone had, are `landWays`'s of `tests/control`
  too. `mask` can be written only where a side has no code: with code
  on every side the table's byte 0 leads to a JUMPDEST, and the code
  with a wider mask is still right.
  `loop_leaves`, with `leaveOk`, `goesOk`, `readOk` and `knowsOk`, and
  `revert_in` with `revertOk` for a REVERT inside a turn, are taken by
  `sumUntil`, `firstOver`, `mixUntil` and `sumOdd` of `tests/do`,
  whose tamper files hold four to seven cases of them
  (`control-flow.md`: step b-2), and held out by `rpow`, `draw` and
  `imt-do`. `mixUntil` alone has a call in such a turn, `sumUntil` two
  ways out, one of them a REVERT, `sumOdd` a branch that joins between
  its two. The upper check's `endsOk` (what a body asks and its stop,
  of both kernels) is theirs, and `maskOk` is `largest`'s.
  `loop_stops` is gone since 2026-12-10, with its plan line `STOP`,
  its tamper cases and the optimizer's fallback to it: a `break` or a
  `throw` in a `for` is read into a body that stops and requires, and
  there is no word that says done to test. Open: a REVERT in a turn
  has one kernel under `tests/` (`sumUntil`; `sumOdd` raises too, and
  its file holds no such case), and a turn that requires and has no
  way out none: held-out `imt-do` alone.
  The rules for regions (`Region.lean`, `ArrLoop.lean`, `carr`) are
  taken by the four kernels of `tests/array`, each rule by two of them
  or more and with mutants its tamper files hold; the mutants change
  what is said of the artifact's code, not the code, so the table is
  the artifact's (`control-flow.md`: step c-2, second part).
  The upper check of a kernel that keeps arrays (`RefineArr.lean`) is
  taken by the four functions there, read by `plain_kernel` since
  c-3a; its mutants change the map, the arrays said kept, an output or
  what a body leaves. A choice over a choice, an array read through a
  loop and a choice with its sides exchanged (`swapOk`) have one
  function each, and `RefineArrTest.lean` as the second user
  (`control-flow.md`: `c-3-refine`, c-3a). A loop that copies the
  call's data read as one node (`copyOk`, `copyOkB`) and its
  CALLDATACOPY over a region (`ccopy` in `carr`) have `sortUnique` and
  `runMax`, with mutants in both tamper files, and a kernel by hand in
  `RefineArrTest.lean` and in `RegionTest.lean` (`control-flow.md`:
  c-4a). A size that is 32 times the node an array was made as long
  as (`csize`), and a copy of that size, have `layer` and
  `RegionTest.lean` (c-4a-2).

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
  to it and with it, and of the revert's own code. A code that keeps
  arrays says `grows`, memory as long as a call says, whose cost is
  then not compared; `hash <offset>` for a KECCAK256 over an array,
  counted at 30 whatever words it takes; and `copy <offset>` for a
  CALLDATACOPY into an array, counted at 3 whatever words it copies.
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
| a call whose return address is no JUMPDEST (`return`) | `landIn`, `landThen`, `landWays`, `tower`, `twoHashes`, `twoPicks`, `twoWaysPlain`, `pickPair` |
| a call with an argument in the slot of another (`argument`) | `landIn`, `landThen`, `tower`, `twoPicks`, `pickPair` |
| a call whose result is said to be another node (`result`) | `landIn`, `landThen`, `landWays`, `tower`, `twoHashes`, `twoPicks`, `twoWaysPlain`, `pickPair` |
| a state after a call that says the results lie 16 bytes from where they were written (`place`) | `landIn`, `landThen`, `landWays` |
| a call that gives an address below the bound the function asks (`bounds`) | `landIn`, `landThen`, `landWays` |
| a function that jumps back to its result and not to its return address (`back`) | `landIn`, `tower`, `twoHashes`, `pickPair`, `pickApart` |
| a call after which a write the function may have written over is still remembered (`forgotten`) | `twoHashes` |
| a join said to remember a write only one side of the branch made (`join`) | `landWays` |

The kinds a Makefile names after `tamper-calls` are those the file must
have, not a choice among them: the generator writes every case it can
for the code. The verifier's own `tamper` and `tamper-facts` files stay.

Two kinds are not the verifier's: they come only of one branch for the
choices of one test (`layout.md`). `asked`, a side that tests another
word than the requirement it is to test, is `pickPair`'s and
`sideAsk`'s; `slots`, a join that says each of two choices lies in the
other's slot, is `pickPair`'s, of a function's branch, and
`pickApart`'s, of the kernel's own: the generator follows the kernel's
own plan for its joins where it can with no requirement known. No case
of a call is written for `pickApart`, whose calls come after a join.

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
| a cost check with no call on the costlier path (`path:any`) | 1: `sphincs` | `control` (`pickApart`: two branches on one test, each dearer on another side) |
| a source's order chosen for gas (`forsLevel`) | none since 2026-12-07: the line reads as the scheme does, and the 504 gas it gave are the optimizer's defect (`layout.md`) | none |
| a hash of whole words (`keccak`, `ccall`) | 1: `merkle` | `control` (`hash-rounds`, `two-hashes`) |
| a word stored where a bit says, for that hash (`HashAt`, `cstore`) | 1: `merkle` | none |
| signed operations, DIV, EXP | 1: `math` (`ints`) | none |
| a build from a second graph, with its certificate (`--hint`) | 1: `poseidon` | `control` (`blendTwice`: of a function's body; none of a kernel in a straight line) |
| no copy of a last read, at the limit every kernel has | 1: `sphincs` | `hash` (`climb8`, 1 gas) |
| the same with `--again 50` | 3: `sphincs`, `poseidon`, `poseidon2` | |
| a table's entry by the turns left (`pick`) | none | `control` (three) |
| bytes kept in memory across a loop's head | none | `hash` (`climb`) |
| a branch, a loop, a jump by a table in a function (`forkVal_in`, `loop_in`, `under_in`, `ways_in`) | none | `control` |
| copies nothing reads dropped where no arrangement is in reach | none kept: two builds take it and lose | none |
| values sent to memory as the stack is laid out, their places taken again (`evict`; `layout.md`) | none; held out, `hash2` | `straight` (`wide`, which nothing else lays out) |
| each operation where it is first needed, where no copy is laid out (`needed_order`) | none | `control` (`lateSum`, built with `--swap 6`: written out, kept by `--placed`, and called) |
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

## Six functions held out

Tried on 2026-12-07 with the tool at `cf94aeb`, to see what it does
with functions it was not built against. Nothing of the trial is in
the repository: the sources, the baselines as fetched and the outputs
are under `.context/heldout/<name>/`, which git ignores (the libraries'
licences are MIT, GPL-2.0-or-later and BUSL-1.1). The rules: `src/`,
`formal/Adder/` and `evmrun/` are not touched; a source is written once
from the baseline's source and not rewritten for gas; the flags are the
defaults; where a code is built, `Gen`'s proof file is checked with
`lake env lean` and the code is run against its baseline in revm on
5,000 inputs or more, with inputs of each kind where random words miss
a path; no tamper cases.

A function is held out until it is used. Once it is the reason for a
change to the tool, it is a function the tool was built against like
any example: the table below says so in its last column, and what the
function then does is no figure of a function not seen.

| Function | From | At | Written by hand for gas |
|---|---|---|---|
| `Create2.computeAddress`, `MessageHashUtils.toTypedDataHash` | OpenZeppelin Contracts, `master` (5.7.0) | `39c69a7` | yes, assembly |
| `FixedPointMathLib.expWad`, `rpow` | Solady, `main` | `ca783f2` | yes |
| `TickMath.getSqrtRatioAtTick` | Uniswap v3-core, branch `0.8` | `6562c52` | no; v4-core's `getSqrtPriceAtTick` (`bea7f6d`) is |
| `SwapMath.computeSwapStep`, with `SqrtPriceMath` and `FullMath` | Uniswap v3-core, branch `0.8` | `6562c52` | `mulDiv` alone |

What happened to each (`adder lean` timed with `time`, the proof file
with `/usr/bin/time -l lake env lean`):

| Function | Written with | Lines | Attempts | Rewritten | `adder lean` | Size | Proof file | Calls that agree | Still held out |
|---|---|---|---|---|---|---|---|---|---|
| `computeAddress` | an ordinary function | 3 | 1 | nothing | 0.15 s | 56 B | 1.0 s, 1.40 GB | 5,025 | yes |
| `toTypedDataHash` | an ordinary function | 2 | 1 | nothing | under 0.01 s | 28 B | 0.9 s, 1.38 GB | 10,025 | yes |
| `expWad` | `Build` | 22 | 1 | nothing | 0.06 s | 386 B | 0.9 s, 0.66 GB | 21,015 | no: the reason for signed operations in an ordinary function (2026-12-07, `language.md`) |
| `getSqrtRatioAtTick` | an ordinary function | 29 | 1 | nothing | 0.04 s | 848 B | 2.9 s, 1.61 GB | 11,055, and 5,000 against v4's | yes |
| `rpow` | an ordinary function | 29 | 1 | not gone on with | refused | | | | yes |
| `computeSwapStep` | an ordinary function, eight called | 128 | 1 | requirements moved (below) | refused, 1.3 s | | | | no: the reason for where a call is made (2026-12-07, `calls.md`) and for a choice between outcomes (`reader.md`) |

The reader took all five ordinary functions as first written (6 to 10
seconds each to elaborate), and each code that was built ran at the
price its `.gas` file gives on every call. `expWad` is written with
`Build` because `Plain.lean` has no signed operation: it needs SDIV,
SAR and SLT. A library function is internal, so its baseline is the
function behind one external function written here (solc 0.8.34,
via-IR, 500 runs). "The entry" is the same external function returning
an argument, and "from Solidity" the same external function asking the
code compiled here at another address: a first call to it in a
transaction, 2,600 gas, of which a later one pays 100. Gas, by path
(`evmrun diff` for a mean, `evmrun gas` and `call` for one call):

| Path | Baseline behind its entry | The entry | Baseline less the entry | Here, called directly | Here, from Solidity |
|---|---|---|---|---|---|
| `computeAddress` | 306 | 180 | 126 | 127 | 3,259 |
| `toTypedDataHash` | 257 | 146 | 111 | 105 | 3,115 |
| `expWad`, a result that is computed | 525 | 146 | 379 | 364 | 3,356 |
| `expWad`, zero (x at most -41.4e18) | 209 | 146 | 63 | 92 | 3,084 |
| `expWad`, `ExpOverflow()` | 211 | | | 53 | 2,881 |
| a tick, on average over 5,000 in range | 1,123 | 185 | 938 | 900 | 3,956 |
| tick 0 | 804 | 185 | 619 | 861 | 3,917 |
| tick 524287, 19 bits set | 1,437 | 185 | 1,252 | 934 | 3,990 |
| tick 887272, the greatest | 1,196 | 185 | 1,011 | 912 | 3,968 |
| tick 887273, `T()` | 246 | | | 93 | |

v4-core's `getSqrtPriceAtTick` returns what v3's does on each of 5,000
ticks in range (it reverts with other data out of range, so only those
are compared): 1,024 gas on average behind the same entry, 725 at tick
0, 1,326 with 19 bits set, 1,073 at the greatest; less the entry 839,
540, 1,141 and 888 where the code here takes 900, 861, 934 and 912.
With `--fall-cheap 1` the code here takes 888 on average, 630 at tick
0 and 1,121 with 19 bits set.

So, of the four that were built: called directly each costs less than
its baseline behind an entry; beside the baseline's body alone it is
level (127 for 126, 105 for 111, 364 for 379, 900 for 938) and on some
paths dearer (a zero `expWad` 92 for 63, tick 0 861 for 619, and v4's
assembly on average, 900 for 839); and from a Solidity contract, which
is where a library function is used, each costs several times the
library inlined, 3,259 for 306 on the first call and about 759 on a
later one.

What was seen, with the message where the tool refused:

- No form for a function too small to pay for a call. `adder fragment`
  refuses all four: `opcode 0x35 at pc 2 is not allowed in a fragment`
  for the two hashes (an argument word is read from calldata), and
  `this kernel has requirements, which only adder lean compiles` for
  `expWad` and the tick. A fragment has no Lean proof either.
- A side of a branch that computes nothing pays a jump. Each of the
  tick's twenty `if (absTick & bit != 0) ratio = ...` is laid out as
  `JUMPI` to the product, and the side with nothing to do goes round it
  by `PUSH2 JUMP`: 34 gas for a bit that is clear and 38 for one that is
  set (`evmrun trace`), where v3's code pays 33 more for a bit that is
  set than for one that is clear (1,437 and 804, 19 bits apart). With
  the test turned round a clear bit would be about 26 and a set one 40
  (estimated). `layout.md` has it as not done (a JUMPI straight to
  the join). Of every artifact under `examples/` and `tests/`, none has
  a JUMPI followed at once by `PUSH2 JUMP`; the tick's code has twenty.
- `rpow` is refused by `adder lean`: `a branch inside a loop's body is
  not laid out: there a choose may only put in order the two words of a
  hash, on a comparison, an ISZERO or an AND with 1` (the body's `if
  and(y, 1)`). Before that the source had already left the library's
  shape twice, as the language has it: the loop runs while what is left
  of `y` is not zero, and here a loop has a count, so the count is the
  number of bits of `y / 2`, nine lines that compute it; and the loop
  reverts from inside, which a body cannot, so whether a product
  overflowed is part of the state and asked after the loop. The choice
  written as arithmetic was not tried: the trial stops at a refusal.
- `computeSwapStep` stops twice. In the library's shape it stops at
  its first requirement: it requires under branches and in the
  functions it calls, 14 times, and a requirement has no place there.
  An ordinary function that requires is an `Outcome`, which no other
  function can take a value from, so `FullMath.mulDiv` as written, the
  first thing `computeSwapStep` calls, cannot be called. The way
  `calls.md` gives was then taken, which moves every requirement and
  leaves each call, branch and statement where it was: a function
  gives the condition as a result and the caller requires it. Each
  function returns what it requires beside its value, and
  `computeSwapStep` asks three things before it returns: what the path
  taken requires before its one checked addition, that addition
  (`Panic(0x11)`), and the rest. Written so, the reader takes it and
  `adder lean` stops at the layout of function 2: `function 2: no swaps
  and pops reach the stack layout a branch or loop needs`, with the
  default flags and with `--moves 40`, `--swap 16`, `--beam 64`,
  `--spill 1`, `--lookahead 8`, `--slack 8` and the first three
  together. Function 2 is `getAmount0Delta`. By seven pieces built as
  kernels of their own, after the refusal and outside the trial's
  function: `mulDiv`
  called for a value and a condition builds (164 B), `mulDivRoundingUp`
  calling it builds (198 B), one value chosen between two calls builds
  (226 B); a value and a condition chosen by one test between two
  calls, or between a call and what is computed in place, do not, in a
  function (the message above) or in the kernel itself (`operation 0:
  no stack arrangement within reach (spilling to memory is not
  implemented)`). So the way `calls.md` gives for a requirement in a
  function cannot be laid out where the function is on one side of a
  branch.
- Signed numbers in an ordinary function: `expWad` could not be one,
  and the tick's sign is written as its top bit (`wshr 255`), its
  magnitude as `wsub 0`, as is `computeSwapStep`'s amount.
- What a Solidity decoder checks of an argument (an `address`, an
  `int24`) the code here does not: it takes the word. On 20 calls with
  other high bytes in the deployer the entry reverts and the code here
  returns the address of the low 20. The runs above are on arguments a
  decoder accepts.

### `computeSwapStep` after the change it was the reason for

With the tool at the commit that makes a call before the branches its
results lie on, and the source as it was: the eight functions are laid
out (27 s), and `adder lean` refuses the kernel's own code: `operation
3: no stack arrangement within reach (spilling to memory is not
implemented)`. There, at a call of three arguments and a constant, 18
values are on the stack and an argument is the lowest of them (seen
with a print added for the trial and taken out). A value and its
condition are read under different tests in `computeSwapStep`, so
nearly every call of the kernel is now made before its branches, and
what they leave is alive together with the five arguments. A kernel in
a straight line that does not fit the stack is given memory for its
most read values; one that branches or calls is not. So the next wall
is one of three: values in memory for a kernel that branches; a
requirement in a function, which takes the pairs away; or one branch
for every `ite` of a test (`calls.md`). Not gone on with.

### What to fix, from the six

The order is a proposal, and nothing was built with it. "Gains" was
written by the rule as it then was, that a change to the optimizer
needs a better artifact outside the function behind it. Since
2026-12-07 the rule is two: a change for gas needs an artifact of
`examples/` or a held-out function outside the code behind it to gain,
with no path dearer; a change that widens what builds needs a held-out
function that does not build without it. By that, 1, 3, 4, 6 and 7 each
have their function.

| | What | Met by | Artifacts under `examples/` that would gain | Needs |
|---|---|---|---|---|
| 1, done 2026-12-07 | a value and a condition chosen by one test, a call on a side | `computeSwapStep` (every function above `mulDivRoundingUp`) | none: no example has the shape; it is the difference between built and refused | the optimizer's layout at a join (`structured.rs`), a kernel under `tests/control` |
| 2, evaluated 2026-12-07 (`verbatim.md`), not to build | an inlined form with a proof: arguments from the stack, requirements, a hash's memory | all four that were built: none pays for a call; by hand 302, 244, 506 and 1,069 for the library's 306, 257, 525 and 1,123 | not measured: every small kernel pays the same call from Solidity (`math`, `algebra`, `babyjubjub`); `poseidon2`'s `hash2` has the form, with no proof | `yul.rs`, the checker's statement of a fragment; packaging |
| 3, evaluated 2026-12-07 (`calls.md`); a choice between outcomes read since (`reader.md`) | a requirement in a function or under a branch | `computeSwapStep` (14 hoisted to 3), `rpow` (a flag in the state) | none in gas | `Lang.lean` (trusted), `FnCode`, `FailsAt`, the reader |
| 4, done 2026-12-07 (`language.md`) | signed operations in `Plain.lean` | `expWad`, the tick, `computeSwapStep` | none in gas; `math`'s `ints` could be an ordinary function | `Plain.lean` (trusted), `Expr.lean` |
| 5, evaluated 2026-12-07 (`layout.md`), not to build | a side that computes nothing, without its jump | the tick, 20 times: 8 gas less a clear bit and 2 more a set one, 861 to 701 at tick 0 and 934 to 964 at 19 bits (measured, scratch) | none: no code under `examples/` or `tests/` has such a side | the layout, and a rule of the upper check for `ite (iszero c) y x` |
| 6 | a branch in a loop's body | `rpow` | none | a rule of `Check.lean`: one user |
| 7, evaluated 2026-12-08 (`control-flow.md`: a loop that ends early, shape ii), not built | a loop that runs while a word is not zero | `rpow` | none | the language |
| 8 | what a decoder checks, as requirements a reader writes | `computeAddress`, the tick, `computeSwapStep` | none | the reader, or a line in each source |

Proposed order: 1 first, since it is the optimizer alone and without
it a function that calls and requires is not built at all; then 2,
which decides whether a library function is worth compiling here
whatever its gas; then 3 and 4 together, as one change to what is
trusted, asked for before it is made; 5 only with a second user, by
the rule; 6 and 7 recorded until another function needs them; 8 is a
few lines in a source and no change to the tool.

After the evaluations of 2026-12-07, each in the file its row names:

- 5 is not to build: no code under `examples/` or `tests/` has such a
  side, and on the tick the turned test makes the costliest path
  dearer (934 to 964).
- 2 is not to build (decided the same day; the reasons are in
  `verbatim.md`). It removes the call (3,259 to 302 on `computeAddress`) and, against a
  library solc inlines, gains 1 to 5 in a hundred on the four; it is
  four stages and 500 to 800 lines, none in a trusted file, and the
  contract deployed is then built from Yul, not from the Solidity
  source.
- 4 is one line of `Read.lean` and a sentence of `Plain.lean`'s head:
  the definitions are `Lang.lean`'s, which `Evm.lean` already uses.
- 3 has a way that works today for a helper called on every path (it
  takes the rest of the function), and a choice between outcomes read
  by the reader, 90 to 180 lines and nothing trusted, covers the rest
  short of sharing the helper's code. That choice was built the same
  day (`reader.md`, "A choice between outcomes"): 201 lines of
  `Expr.lean` and 73 of `Read.lean` where 50 to 100 and 40 to 80 were
  estimated, nothing trusted. `computeSwapStep` as its library writes
  it asked for it; what it gets of it is below.

### `expWad` and `computeSwapStep` after signed operations and a choice between outcomes

Looked at again on 2026-12-07 in `.context/heldout`, after the two
changes they were the reasons for. Nothing here was built into the
repository.

- `expWad` as an ordinary function (`sltW`, `sdivW`, `sarW` for the
  three signed instructions): read in 9.6 s, 386 B and 364 gas, the
  same bytes as the code from `Build` (`cmp`), before and after the
  choice between outcomes went in. Its theorem states the function, on
  `propext` and `Quot.sound`.
- `computeSwapStep` as its library writes it: each function requires
  where it stands and is given what follows it, an `if` is an `if`,
  and no function is marked `@[plain_fn]`, since one that requires
  cannot be. How far each piece goes:

  | Piece | Read | Ends | Laid out | Proof file |
  |---|---|---|---|---|
  | `mulDiv` | 0.9 s | 2 | 189 B, 476 gas | 1.3 s |
  | `mulDiv`, requirement hoisted and value chosen (for comparison) | | 1 | 152 B, 407 gas | 1.1 s |
  | `mulDivRoundingUp` | 1.2 s | 4 | 303 B, 676 gas | 1.7 s |
  | `getNextSqrtPriceFromInput` | 1.5 s | 9 | refused: no stack arrangement within reach, operation 92 | |
  | `computeSwapStep` | 32 s, with Lean's limit of steps lifted | 30,600 | not tried | |

  The gas is the model's, on the costlier path; the three codes were
  not run beside Solidity's, there being no harness for a piece.
- It stops in three places.
  1. A flag passed as a constant (`add`, `roundUp`) and taken by `if`:
     Lean's kernel does not finish `f.link` (`reader.md`). Taken by
     `match` on a `Bool` it does, and the pieces above are written so.
  2. `getNextSqrtPriceFromInput`: read and tied to the function, and
     not laid out. Its 15 requirements are 51 choices, and the stack
     is out of reach as it was for the hoisted function
     (`layout.md`).
  3. The whole function: 30,600 ends, 30,599 choices, 31,761
     requirements and 215,481 bindings. Every `if` of the library
     whose sides go on with the same statements is a choice in the
     middle of a body, and the reader has a choice only at the end: it
     reads what follows once a side. The hoisted source is 128 lines
     and one end.
- So the library's shape is read function by function, and the whole
  is not: what it needs next is a choice joined before what follows
  it, and one branch for the choices of one test (`layout.md`, b and
  d). The hoisted form stays the one that is nearest a build.

### The pieces after one branch for the choices of one test

Built again on 2026-12-07 with the old binary (`5843c99`) and the one
with b in (`26acfc5`), one after the other, sources as they were. The
gas is the model's, on the costlier path.

| Piece | Before | `adder lean` | After | `adder lean` |
|---|---|---|---|---|
| `mulDiv` | 189 B, 476 | 0.2 s | the same bytes | 0.6 s |
| `mulDiv`, requirement hoisted | 152 B, 407 | 0.2 s | the same bytes | 0.2 s |
| `mulDivRoundingUp` | 303 B, 676 | 0.7 s | 230 B, 467 | 1.2 s |
| `getNextSqrtPriceFromInput` | refused, operation 92 | 34.2 s | refused, operation 92 | 35.6 s |
| `computeSwapStep`, requirements hoisted | refused, operation 3 | 31.6 s | refused, operation 3 | 45.4 s |

- `mulDivRoundingUp`: its four reverts went from 428, 490, 544 and
  613 gas with their data to 385, 431, 395 and 444, and its proof
  file is checked in 2.4 s and 1.68 GB.
- The two that are refused are refused as before, and a calldata
  word read again where it is needed (c), written and tried, lays
  out neither: what fills the stack is computed, not loaded
  (`layout.md`, "After b, and c tried").

## Candidates for the next functions to hold out

Read on 2026-12-07, and only read: nothing was fetched into
`.context/heldout`, written or built. The place of the tool is a function
large enough to bury the cost of a call, so each candidate costs 10,000
gas a call or more by its project's own figure, or by its size where the
project gives none, and no two are of one nature. The sources were read
through summaries of their pages, not line by line: a count of loops or
branches below is what a summary said, and a gas figure is the project's,
on its compiler and inputs, not a run here. "Today" is a judgement from
the structure read; no function was written to try it.

| | Function | Nature | Baseline and its gas | Written by hand for gas | In today's language | What stands in the way |
|---|---|---|---|---|---|---|
| A | the path of an incremental Merkle tree over Poseidon T3 (zk-kit `InternalBinaryIMT._verify`, poseidon-solidity `PoseidonT3`), root and depth as arguments | a Merkle path over a hash on a modulus | 21,124 a hash by the hash's README; twenty levels are then about 420,000, a product and no figure of the project's | the hash, in assembly; the loop is Solidity | yes: `examples/merkle`'s loop with `examples/poseidon`'s permutation as its hash | nothing; the function as deployed reads the root from storage |
| B | `accumulateRelationEvaluations` of the Honk verifier (Aztec, `Relations.sol`) | a piece of a proof's verifier: about 700 lines of ADDMOD and MULMOD in a line, one modulus | none found; a second version of the whole verifier is one block of Yul from a template | that second version | yes for this function; the verifier around it, no | around it: four precompiles, arrays in memory |
| C | `MiMCSponge` behind Tornado's `hashLeftRight` (circomlibjs) | a hash on a modulus, rounds written out | none found; the code is made by a script that writes opcodes | yes, by its generator | yes | nothing; close to the two Poseidons already under `examples/` |
| D | P-256 verification (Daimo `P256Verifier`; FreshCryptoLib; SCL) | a signature's verifier, two moduli | 330,000 (Daimo, Solidity); 200,000 and 155,000 to 163,000 (FCL and SCL, by their papers and README) | FCL and SCL, in Yul with a table | no | the inverse is the modexp precompile; a turn of the loop adds a point or not by two bits; FCL's table is memory |
| E | `ecMul` of witnet's `EllipticCurve` on secp256k1 | curve arithmetic with the modulus an argument | 350,939 on average by its README (solc 0.6.12) | no | no | `invMod` loops until a remainder is zero; a turn of `jacMul` adds or not by a bit |
| F | `LogExpMath.pow` of Balancer V2 | signed fixed point: a logarithm and an exponential in a line | none found | no | yes since signed operations are read (`language.md`) | nothing known; each of about two dozen tests chooses two values at once (`layout.md`: one branch for the choices of one test) |
| G | `StableMath._calculateInvariant` of Balancer, `getD` of Saddle | Newton's iteration over an array of balances | none found | no | no | the loop ends when two turns agree, within 255, and reverts if none do |
| H | `SHA1.sol` of ENS's DNSSEC oracle | a hash over bytes of any length | about 38,000 a block of 64 bytes (solsha1's README) | yes, all assembly | no | the schedule of 80 words is memory the code writes; a state of 16 words and five more is beyond a stack's reach; the padding depends on the length |
| I | `MerkleProof.processMultiProof` of OpenZeppelin | a Merkle proof of several leaves | none found; a hash a flag | no (made from a template) | no | each turn writes a hash into an array that a later turn reads |
| J | the NTT of ZKNOX's ETHFALCON | arithmetic on 512 coefficients modulo 12,289 | 76,000 for one product of polynomials, 1.4 to 3.8 million a verification (its README) | yes, Yul | no | the coefficients are an array in memory rewritten in place; the table of roots is another contract's code |

By what stands in the way, of the ten:

| What | Functions | Count |
|---|---|---|
| nothing: writable today | A, B, C, F | 4 |
| memory a kernel writes (an array, a schedule, a table) | H, I, J, and D as FCL has it | 3, and 1 in one form |
| a branch in a loop's body | D, E | 2 |
| a loop that ends on a condition | E, G | 2 |
| a precompile | D (B's verifier, outside the function) | 1 |
| a state beyond the stack's reach | H | 1 |
| code or data outside the call | J (A as deployed: storage) | 1 |
| signed operations | none since 2026-12-07 (F was) | 0 |

- Left out, each for a reason: PRBMath's `pow` (6,635 gas on average
  by its README, 10,637 at most: under the bar), Lyra's
  `BlackScholes` (F's nature; no figure found), an Ed25519 verifier
  (D's nature, with H's memory for SHA-512), StarkWare's
  `HornerEvaluator` (a loop on one modulus, as `examples/starknet`
  began).
- What the four that are writable would show: A a large function made
  of what two examples hold, against a hash in assembly; B a body of
  some 700 lines in a line, where a stack out of reach is met by
  values kept in memory, which a kernel that does not branch has; C
  little the Poseidons do not; F signed arithmetic in an ordinary
  function, and two values chosen by one test two dozen times.
- The wall most candidates meet is memory a kernel writes: three of
  ten outright. It is a goal the language names and has not begun.

## Four of the candidates, held out

Tried on 2026-12-07 with the tool at `5843c99`, before anything that
follows was changed, by the rules of the six above: `src/`,
`formal/Adder/` and `evmrun/` not touched, the baseline's source read
line by line and the Lean source written once, the default flags, and
nothing in the repository (`.context/heldout/<name>/`; the licences are
MIT, GPL-3.0 and Apache-2.0). What had to be written again because the
reader or `adder lean` refused it is listed, each with the message. The
candidates are A, C, F and B of the table above.

| | Function | From | At | Written by hand for gas |
|---|---|---|---|---|
| A | `InternalBinaryIMT._verify` over `PoseidonT3`, root and depth as arguments | zk-kit.solidity, `main` (`imt.sol` 2.0.0-beta.12); poseidon-solidity 0.0.5 as `examples/poseidon/baseline` has it | `d76931c` | the hash, in assembly |
| C | `MiMCSponge` | circomlibjs 0.1.8, `mimcsponge_gencontract.js` | `48b3ab3` | written in opcodes by its generator |
| F | `LogExpMath.pow`, with `exp`, `_ln` and `_ln_36` | balancer-v2-monorepo | `e91a2b6` | no |
| B | `accumulateRelationEvaluations` | aztec-packages, `barretenberg/sol/src/honk` (`Relations.sol`, `Fr.sol`) | `10ed5e2` | no; a second verifier of the project is Yul |

What happened to each (`adder lean` with `time`, the proof file with
`/usr/bin/time -l lake env lean`; the four were run at once, so the
times are of a machine doing four things):

| | Written with | Lines | Attempts | Written again | `adder lean` | Size | Proof file | Calls that agree | Still held out |
|---|---|---|---|---|---|---|---|---|---|
| A | an ordinary function, the example's `poseidonT3` called once a turn | 23 | 2 | three choices in the loop's body, as arithmetic | 165 s (with the hash's hint, since: 158 s for 100 s without) | 11,041 B (13,613 B) | 59 s, 2.05 GB (42 s, 3.00 GB) | 6,354 | no: what a hint for a function's body was held to (2026-12-07, `layers.md`) |
| C | an ordinary function, a fold over 219 constants | 14 and the constants | 2 | the constants, reduced (since built as they come: the same bytes) | 41 s | 11,082 B | 56 s, 2.35 GB | 10,343 | no: what a source constant not below the modulus was held to (2026-12-07, `layers.md`) |
| F | an ordinary function, four called | 167 | 1 | nothing | 5.7 s | 2,469 B | 15 s, 1.81 GB | 40,506 | no: what one branch for the choices of one test was held to (2026-12-07, `layout.md`, where its figures after are) |
| B | an ordinary function, its ten relations called, 77 calldata words | 501 (388 of code) | 2 | the fold that batches the 31 values | refused, 100 s (since: 231 s written out, 138 s called) | (3,619 B written out, 4,114 B called) | (13 s, 2.00 GB and 15 s, 1.88 GB) | none (each relation alone: 9,001; since: 9,001 each form) | no: what the order by need was held to (2026-12-08, `layout.md`) |

Gas. A library function is behind an entry written here, as before;
`MiMCSponge` is a contract of its own and has no entry to take off.
"From Solidity" is a contract written here that asks the code at
another address, the first call to it in a transaction.

| Path | Baseline behind its entry | The entry | Baseline less the entry | Here, called directly | Here, from Solidity |
|---|---|---|---|---|---|
| A, a path of 1 level | 22,687 | 517 | 22,170 | 16,792 | 20,578 |
| A, 16 levels | 314,192 | 517 | 313,675 | 265,042 | 271,066 |
| A, 20 levels | 391,909 | 517 | 391,392 | 331,242 | 337,864 |
| A, 32 levels | 624,918 | 517 | 624,401 | 529,842 | 538,258 |
| A, a level whose index is neither 0 nor 1: reverts (mean of 400, depths in turn) | 145,244 | | | 268,017 | 273,870 |
| A, a sibling at a level not below the modulus: reverts (400) | 153,233 | | | 267,992 | 273,845 |
| A, both, at two levels: reverts (600) | 103,654 | | | 270,651 | 276,528 |
| A, a leaf not below the modulus: reverts before any hash (400) | 550 | | | 50 | 5,855 |
| A, a length or the depth that does not match: reverts before any hash (400 each) | 597 to 623 | | | 133 | 5,938 (the depth) |
| A with its hash's hint, 1 level | 22,687 | 517 | 22,170 | 12,403 | 16,189 |
| A with the hint, 16 levels | 314,192 | 517 | 313,675 | 194,818 | 200,842 |
| A with the hint, 20 levels | 391,909 | 517 | 391,392 | 243,462 | 250,084 |
| A with the hint, 32 levels | 624,918 | 517 | 624,401 | 389,394 | 397,810 |
| A with the hint, an index neither 0 nor 1: reverts, and loses (400) | 145,244 | | | 197,002 | 202,856 |
| A with the hint, a sibling not below the modulus: reverts, and loses (400) | 153,233 | | | 196,977 | 202,831 |
| A with the hint, both, at two levels: reverts, and loses (600) | 103,654 | | | 198,934 | 204,812 |
| A with the hint, a leaf not below the modulus (400) | 550 | | | 50 | 5,855 |
| A with the hint, a length or the depth that does not match (400 each) | 597 to 623 | | | 133 | 5,938 (the depth) |
| C, any words | 20,546 | none | 20,546 | 16,964 | 20,031 (the baseline from Solidity: 23,613) |
| F, `_ln_36`, x = 1.05, y = 2 | 2,022 | 146 | 1,876 | 2,231 | 5,241 |
| F, `_ln`, x = 2, y = 3 | 2,456 | 146 | 2,310 | 3,182 | 6,192 |
| F, `_ln`, x = 1e-9, y = 1.5 | 3,078 | 146 | 2,932 | 3,197 | not run |
| F, y = 0 | 209 | 146 | 63 | 1,741 | 4,751 |
| F, x = 0 | 227 | 146 | 81 | 1,818 | not run |
| F, `BAL#006` (x out of range), the mean of its inputs | 320 | | | 1,600 | 4,458 |
| F, `BAL#008` (the product out of range), the mean of its inputs | 1,688 | | | 1,738 | 4,596 |
| B, the library's code called directly | 38,120 | 5,585 | 32,535 | no code (since: 7,711 written out, 8,264 called) | no code (since: 16,869 and 17,422; the library asked by a contract, as its verifier does: 47,278) |
| B, the stretch of the verifier written by hand that computes the same (below), its inputs in memory | | | 9,791 | 7,711 written out, 8,264 called | |
| B, that verifier asking the code here in the stretch's place, the address cold: loses | | | 9,791 | | 10,340 to 11,113 written out, 10,893 to 11,666 called |
| B, the same with the address warm | | | 9,791 | | 7,840 to 8,613 written out, 8,393 to 9,166 called |

- A, by level: the baseline pays 19,429 a level (the slope from 16 to
  20; the library alone is 18,049 as deployed, and the Solidity around
  it about 1,380), the code here 16,550 called directly and 16,700
  from Solidity. Asked from Solidity it is 0.91 of the baseline at one
  level and 0.86 at 16 and at 20: the call is paid for by the first
  hash. The contract that asks pays 3,786 over the direct call at one
  level and 6,622 at 20, the 2,600 of a first call and about 150 a
  level for the two arrays it copies and checks.
- A and the hint. `examples/poseidon`'s T3 is 11,658 gas because it is
  built from a second graph (`--hint`, `layers.md`); the same graph
  without it is 16,333 with the default flags, and with it 11,922
  (measured here, both). `adder lean` takes a hint only for a kernel
  that is modular arithmetic in a straight line: a kernel with a loop
  or a function goes another way and the flag is not read (`main.rs`;
  read, not run). So a level here gives up about 4,400 gas, and with
  the hint a path of 20 would be about 243,000 for the baseline's
  391,909 (estimated: 20 times 16,550 less 4,411).
- A with the hint, built since (2026-12-07, `layers.md`: a hint for a
  function's body; the source as it was, the flag and the example's
  graph of T3 added to the command). A level is 12,161 for 16,550
  (the slope from 16 to 20), and a path of 20 is 243,462, measured,
  for the 243,000 estimated: 0.62 of the baseline called directly and
  0.64 from Solidity, where it was 0.85 and 0.86. Every kind of input
  agrees again with the library (6,354 calls directly and as many
  from Solidity, each at its model's price). The three paths that
  lose still lose, by less: a call the library reverts at a level
  hashes every level here, 197,002 for 145,244, 196,977 for 153,233
  and 198,934 for 103,654, which is 1.29 to 1.92 times the baseline
  where it was 1.75 to 2.6. The two reverts before any hash are what
  they were, 50 and 133: the copy taken by price alone had them 6 and
  3 dearer, and a copy with a hint is now taken only where no way
  through is dearer.
- A, what the first writing was refused for: `a branch inside a loop's
  body is not laid out: there a choose may only put in order the two
  words of a hash, on a comparison, an ISZERO or an AND with 1`. The
  body chose three times: which error a level has, which of the hash's
  two words comes first, and whether an earlier error is kept. Each
  was written again as arithmetic (`x + b * (y - x)`), nothing else.
- A, where the first writing had already left the library: a
  requirement in the loop's body is a number in the state (0, 1 or 2
  for the two errors), asked after the loop, so a call that the
  library reverts at a level hashes every level here first (268,017
  for 145,244, 267,992 for 153,233 and 270,651 for 103,654: 1.75 to
  2.6 times the baseline, the three rows of the table that lose); `self.root` and `self.depth` are arguments, in the
  harness too, so two SLOADs are not in the baseline's figure; nothing
  is checked of the call's data, and the runs are on data a decoder
  accepts.
- C: the code here is 0.83 of the generator's called directly and 0.85
  from Solidity (11,082 B for 11,698): 375 of its 659 ADDMODs are ADDs,
  and the stack is moved less. By default `adder lean` also wrote the
  loop form, 7,139 B and 25,285 gas, dearer than the baseline; no
  proof file was made of it.
- C, a defect of the tool. The generator's constants are raw digests
  and 169 of 218 are not below the modulus. Written so, the reader
  takes them, `adder lean` builds, its Rust check passes, and `Gen`
  stops: `the upper check refuses a fact`. The optimizer writes a
  constant as its residue, and `tagIs` in `Refine.lean` takes a
  literal for a source constant only where the two are equal. The
  constants were reduced by a script and the code came out the same
  bytes. Fixed since (`layers.md`: a source constant not below the
  modulus): from the constants as they come the code is the same
  bytes and the proof file is written and checks.
- C, what is not the baseline's: the generator's entry runs INVALID on
  another selector, and the code here answers any selector.
- F builds as first written, and is dearer than its library on every
  path: by 150 to 870 gas where the power is computed, and by 1,500
  to 1,700 where the library returns or reverts at once. Two things,
  both from how a choice is laid out. The logarithm is computed on
  every path, before the tests of `y == 0` and `x == 0` and the two
  bounds: its value is read on a side of each of several choices, so
  it lies in no side (17 SDIVs at `y = 0` where the library runs
  none). And an `if` that assigns two values is two branches: 63
  JUMPIs at `x = 2, y = 3` for the library's 39, with the same 42
  SDIVs. Of its 60 choices 48 are on a test that has more than one.
  From Solidity it is 2.1 to 2.4 times the library: 3,010 for the
  call on a function of 2,000 to 3,000.
- F, where the first writing left the library: `exp` and `_ln` call
  themselves once on a side, and what follows that `if` is a function
  the side calls; solc's check of a divisor against zero is not
  written (`sdivW` gives 0; no input run reaches one). The library is
  solc 0.7's: the baseline is its source under 0.8.34 with the pragma
  changed and each body in `unchecked`, since no solc 0.7 runs here.
- B is read and not laid out, in either of the two kernels the reader
  writes. With the relations called (162 nodes, 100 s): `[structured,
  shared] not emitted: function 5: operation 34: no stack arrangement
  within reach (spilling to memory is not implemented)`, and as
  written `operation 20`, the same. With them written out (904 nodes,
  287 s): `[structured, shared] not emitted: operation 23`, and as
  written `operation 793`, the same message. Called, the kernel holds
  the 31 results of ten calls until they are batched; written out, it
  reads 77 calldata words, and what a kernel with a negation keeps in
  memory is only what it computes and reads twice, never a calldata
  word (read from `structured.rs`, the stack at the operation was not
  printed). The second is `layout.md`'s way c, a calldata word read
  again where it is needed.
- B, laid out since (2026-12-08, `layout.md`: each operation where it
  is first needed; the source as it was). The stack was printed where
  each build stopped, and what filled it was not the calldata words:
  called, the 31 results of the ten calls, each read once by the batch
  and all made before it; written out and as written, the same 31
  values. The remedy is an order and no memory, tried only where no
  copy is laid out. Written out it is 3,619 B and 7,711 gas, called
  4,114 B and 8,264: 0.24 and 0.25 of the library less its entry
  (32,535), 0.30 and 0.32 of the ten relations less theirs (25,458),
  and 567 and 661 over the ten as kernels of their own (7,144 and
  7,603 below), which is the batch. It has one path, and no input on
  which it loses in gas. Where it differs from the library is what it
  was: a word at or above the modulus, on which the function read
  here is another (below), and those calls are not among the 9,001.
  The shared copy of either form is still refused, so the code reads
  a calldata word at each reader and shares nothing between
  relations.
- B beside a verifier written by hand, 2026-12-08, measured only. The
  library is Solidity nobody tuned; the same repository at the same
  commit has the verifier in assembly (`optimised/
  honk-optimized.sol.template`, 5,013 lines), and the stretch of it
  from the arithmetic relation to the batched sum computes the
  library's function: 1,138 lines, cut out as they are and put behind
  an entry written here that copies the 77 argument words to where the
  stretch reads them in memory, with the two lines that make eta's
  powers, which that verifier has from its challenges. Compiled as the
  verifier's project compiles (the legacy pipeline, the optimizer at
  one run; solc 0.8.34 here for its 0.8.37; with no optimizer or with
  via-IR the stretch is too deep in the stack to compile). It returns
  the word the code here returns on the 9,001 inputs of each kind
  below the modulus.

  | What is compared, on the same 77 words | The verifier's stretch | The code here, written out | Called |
  |---|---|---|---|
  | the stretch alone: its inputs in memory, paid for, nothing placed; the code here called directly, its return with it | 9,791 | 7,711 (0.79) | 8,264 (0.84) |
  | the verifier asking the code here in the stretch's place, the first call to that address, the call's data built above its memory: loses | 9,791 | 11,113 (1.14) | 11,666 (1.19) |
  | the same, the call's data in memory already paid for: loses | 9,791 | 10,634 (1.09) | 11,187 (1.14) |
  | the same, the 77 words lying where the call's data is, nothing copied: loses | 9,791 | 10,340 (1.06) | 10,893 (1.11) |
  | the three with the address warm | 9,791 | 8,613, 8,134, 7,840 (0.88 to 0.80) | 9,166, 8,687, 8,393 (0.94 to 0.86) |

  How each was cut: the stretch by `evmrun stretches` at two LOG0 put
  around it, less the 379 of the second (a twin with nothing between
  them gives 379; the difference of the two contracts' gas gives 9,794,
  three more for a copy the compiler makes in one); a call by the gas
  of a contract that asks less its twin that does all the same before
  the first LOG0 and nothing after (`evmrun gas`). Warm is the same
  contract with the address's code size read first. Of what asking
  costs over the 7,711: 2,600 or 100 for the address, 29 around the
  call, 294 to copy 77 words and 479 for the memory they lie in.
  Where the difference of the stretches is (`evmrun prof`): the
  verifier's stretch moves the stack for 3,718 where the code here
  does for 2,153, and reads or writes memory 379 times for about
  1,140 where the code here loads a calldata word 331 times for 993;
  the arithmetic is 3,494 for 3,258, with 136 of the code's sums an
  ADD.
  So against code written by hand the code here is 0.79, not the 0.30
  it is of the library, and a verifier that calls it once for a proof
  pays more than it saves: the address is cold, and an access list
  that warms it costs 2,400 to save 2,500. What would keep the 0.79
  is the code in the verifier's own, which is the inline form, not
  built. The verifier's whole cost was not run: it needs a proof.
- B, a word at or above the modulus, where the function read here is
  not the library's: neither verifier can give it one. Each requires
  every word of a proof it reads as a scalar to be below the modulus
  (`FrLib.fromBytes32` in the Solidity one; a loop over the sumcheck's
  slots in the one in assembly), and the challenges and the two
  derived values are reduced where they are made (read in both, not
  run).
- B, what was written again, and it was Lean's kernel that refused, not
  the reader. The library's loop that batches, `accumulator +
  evaluations[i] * challenges[i - 1]` over 30, was first a `foldl` over
  the list zipped with the challenges: `Lean's kernel did not finish an
  equation in 120 s` (302 s of wall time, 10.5 GB alone). On copies:
  each relation alone is tied in 3 s, the ten calls with no fold in 5.6
  s, a fold of two values where one holds `x - 3` does not finish, and
  the same sum written out is tied in 2 s. The remedy the message
  names, the constant first, was tried on a copy (14 lines) and did
  not help. Written with the loop's own state, the pair of the
  accumulator and `i`, it is read in 4.4 s. A limit of 30 s took about
  120 s to stop the kernel.
- B, where the first writing left the library: the library fills an
  array of 31 in memory and a relation writes its entries, where here
  a relation returns them; and `Fr` is read as a residue, `a - b` as
  `fadd a (fneg b)`, where the library's `addmod(a, P - b, P)` wraps for
  a `b` above `P`. Its verifier loads every evaluation through a check
  that it is below the modulus, so no such call reaches the function
  there.
- B, each relation as a kernel of its own, made after the refusal and
  outside the trial's rule of one writing: all ten are laid out in both
  forms and proved (20 files, 2.8 to 5.6 s and 1.5 to 1.75 GB each;
  the axioms printed for two), and each agrees with the library's
  relation on 9,001 calls of residues, every call at its model's
  price. On words at or above the modulus nine of the ten differ from
  the library, as said above, and those calls are left out. The
  library's relation is behind an entry of the library's kind, which
  decodes the 77 words into memory: 5,926 gas alone.

  | Relation | Library behind that entry | Less the entry | Here, written out | Here, called |
  |---|---|---|---|---|
  | arithmetic | 1,112 B, 7,410 | 1,484 | 311 B, 471 | 356 B, 503 |
  | permutation | 1,266 B, 8,202 | 2,276 | 264 B, 795 | 311 B, 832 |
  | lookup | 1,295 B, 8,215 | 2,289 | 254 B, 678 | 302 B, 716 |
  | delta range | 1,562 B, 7,942 | 2,016 | 317 B, 646 | 369 B, 702 |
  | elliptic | 1,660 B, 9,209 | 3,283 | 304 B, 944 | 352 B, 979 |
  | memory | 2,407 B, 10,847 | 4,921 | 459 B, 1,231 | 706 B, 1,330 |
  | ROM | 911 B, 7,122 | 1,196 | 184 B, 346 | 230 B, 382 |
  | non-native field | 1,695 B, 9,236 | 3,310 | 357 B, 823 | 404 B, 861 |
  | Poseidon, external | 1,302 B, 8,304 | 2,378 | 256 B, 735 | 307 B, 784 |
  | Poseidon, internal | 1,422 B, 8,231 | 2,305 | 310 B, 475 | 357 B, 514 |
  | all ten | | 25,458 | 3,016 B, 7,144 | 3,694 B, 7,603 |

  The library spends 10,249 of its 38,120 on MLOAD, MSTORE and
  CODECOPY and 3,760 on its 252 MULMODs and 218 ADDMODs (`evmrun
  prof`). Estimated and not measured: the whole function at about
  8,000, the ten above and the 30 products and sums of the batch,
  if reaching the 77 words cost nothing. Measured since: 7,711
  written out and 8,264 called.
- Whether a call's cost is buried, of the three that built: A pays the
  first call to another address, 2,600, and what its contract copies,
  out of 20,000 a level; C pays 3,067 on 17,000 and stays 0.85 of its
  baseline; F pays 3,010 on 2,000 to 3,000 and is twice its library.
  B's baseline is itself asked by its verifier across a call, 9,158
  over the direct figure.

By what stopped or cost each, of the four:

| What | Function | Was it known |
|---|---|---|
| a stack out of reach where calldata words are many | B | yes for `computeSwapStep` (`layout.md`, a and c); B is a second function. Since: B's was the order of its operations, and it is laid out |
| two branches for two values of one test, and what every side reads computed before any | F | the first, yes (`layout.md`, b); the second is the same change |
| a requirement in a loop's body | A (a flag in the state, asked after the loop) | yes (`control-flow.md`); evaluated there since, 2026-12-08: shape i, not built |
| a choice in a loop's body | A (written as arithmetic) | yes, with its message |
| a hint for a kernel that calls or loops | A (4,400 gas a hash) | no; built since for a function's body |
| a source constant not below the modulus | C (reduced by hand) | no: a defect, fixed since |
| a fold Lean's kernel does not finish | B (written as the loop's state) | the message's case, but its remedy did not help here |

## A and C brought into `examples/`, 2026-12-08

`examples/imt` is A and `examples/mimc` is C, each in the shape of an
example. The sources are the trial's files as they were: the graphs
exported, the codes and the proof files `Gen` writes are the same bytes
as the trial's last builds (`cmp`), and a `regen` of each gives them
again. What an example has and the trial had not: a `Statements.lean`,
tamper cases, the comparison from a Solidity contract in `make diff`,
`make cost`, a crate.

- C's baseline is the generator's code as bytes
  (`baseline/generated/MiMCSponge.hex`, 11,698 B, the loader in front
  of it cut), and the constants in `Consts.lean` are read out of those
  bytes by the example's crate: the 219 words pushed right before an
  ADDMOD, in order. Whether a contract deployed somewhere has those
  bytes was not checked: two searches found no address of the
  three-argument hasher (the one Tornado Cash's pools use is of an
  older generator, with two), and nothing was fetched from a chain.
- A's baseline is no longer a copy of the library with the root and
  the depth turned into arguments. It is zk-kit's file as it is,
  behind a contract that stores the two where the library reads them
  (`Library` of `Harness.sol`); `Entry` is that contract with no
  library, and `Asks` the same contract asking the code here. So "less
  the entry" is one command's figure less another's, and the two SLOADs
  are in the library's figure. The calls are the example's crate's
  (`imt-rs`: thirteen kinds, depths 0 to 32 in turn, the hashes by the
  deployed library run in revm), not the trial's, so the rows that
  revert are means over other calls than the table above.
- A has `tamper-facts` alone, 30 cases: `Gen.tamper` and every kind of
  `tamper-calls` stop on its plan (why, and what each would take, is
  the section after this one). C has `tamper` and `tamper-facts`.

Gas (`make -C examples/imt gas`, `make -C examples/mimc diff`; a row
that reverts is a mean of 400 calls):

| Path | The entry alone | Library behind the entry | The entry asking the code here | The code here, called directly |
|---|---|---|---|---|
| A, no level: loses asked | 24,834 | 25,096 | 28,193 | 242 |
| A, 1 level | 44,734 | 66,855 | 60,403 | 12,403 |
| A, 2 | 44,734 | 86,356 | 72,713 | 24,564 |
| A, 4 | 44,734 | 125,503 | 97,333 | 48,886 |
| A, 8 | 44,734 | 202,928 | 146,574 | 97,530 |
| A, 16 | 44,734 | 358,360 | 245,056 | 194,818 |
| A, 20 | 44,734 | 436,222 | 294,298 | 243,462 |
| A, 32 | 44,734 | 669,086 | 442,024 | 389,394 |
| A, an index neither 0 nor 1 at a level, reverts: loses | 44,087 | 198,454 | 242,429 | 193,050 |
| A, a sibling not below the modulus, reverts: loses | 44,087 | 189,523 | 242,405 | 193,026 |
| A, both, at two levels, reverts: loses | 44,087 | 143,221 | 242,415 | 193,036 |
| A, a leaf not below the modulus, reverts: loses asked | 44,087 | 44,119 | 49,422 | 50 |
| A, the siblings' length not the depth, reverts: loses asked | 44,087 | 44,192 | 49,506 | 133 |
| A, the indices' length not the depth, reverts: loses asked | 44,087 | 44,166 | 49,523 | 133 |
| A, the depth not the arrays' length, reverts: loses asked | 44,734 | 44,813 | 50,152 | 133 |
| A, the mean of the 5,000 calls of `make diff`, 3,041 reverting | | 195,246 | 169,335 | 119,782 |
| C, any words (the generator's code in the library's place: 20,546 direct, 23,613 asked) | | | 20,031 | 16,964 |

- A level is 19,466 in the library and 12,161 here (the slope from 16
  to 20), 0.62; 20 levels less the entry are 391,488, and 249,564
  asked (0.64) or 243,462 direct (0.62).
- What asking costs over the direct call, less the entry: 3,266 at one
  level, 5,504 at 16, 6,102 at 20 and 7,896 at 32, so about 150 a
  level for the two arrays over some 3,100, of which 2,600 are the
  first call to an address; 3,117 at no level.
- The rows that lose. At a level at fault the library stops and the
  function hashes on: less the entry 154,367, 145,436 and 99,134 for
  193,050 direct. Where little is done the call is what costs: the
  library is 32 to 105 over the entry on a call refused before any
  hash and 262 on a path of no level, and the contract that asks 5,335
  to 5,436 and 3,359.

Time and memory, on one machine, the earlier figure first
(`/usr/bin/time -l`):

| What | Before | After |
|---|---|---|
| `make check`, every Lean build up to date | 263.25 s, 2.96 GB | 292.43 s, 2.98 GB |
| `make check`, every file built on `Read.lean` rebuilt | 581.88 s, 3.04 GB (run for the stage before) | 773 s, 3.11 GB: that run and the two below, added, not one run |
| `make -C examples/mimc check`, its package's build removed | | 79.83 s, 2.88 GB |
| `make -C examples/imt check`, its package's build removed | | 111.36 s, 3.11 GB |
| the proof file alone, `lake env lean` | | C 30.4 s, 2.78 GB; A 37.4 s, 3.07 GB |
| every `adder lean` of the Makefiles, one after another | 1,006.4 s as recorded, 876 less `lateSum`'s 130.3 (`layout.md`) | 1,066: the 876 and the two below, added |
| `make -C examples/mimc regen`, the graph and the proof file with it | | 28.42 s, 1.39 GB |
| `make -C examples/imt regen`, likewise | | 161.10 s, 1.40 GB |

The peak of a check is now A's proof file where it is rebuilt.

## Why `examples/imt` has no tamper file of its code, 2026-12-08

Evaluated only: read from `Gen.lean` and from the two commands run on
the artifact, nothing changed. The plan of `verify` is two
requirements, a loop whose turn calls function 0 (the hash), two more
requirements and the end; function 0 is one piece and calls nothing.

- `tamper` on a plan. `Gen.corrupted` sends every plan that has a LOOP
  to `tamperLoop`, and a plan without one to `tamperRequire`.
  `tamperLoop`'s four cases are all of a loop that reads a table (an
  entry, the mask, the shift, the table's place), and `firstLoop`, which
  finds the loop, knows a loop whose turn is one piece (`.loop`) and
  not one whose turn is a plan of its own (`.turns`, a turn that
  calls). It passes the two requirements and stops at the loop with
  "tamper cases need a kernel with no branch on an input before its
  first loop", which names a branch where there is none. Past that it
  would stop at "the loop's body reads no table". The cases of a first
  requirement, which this code begins with, are not tried for a plan
  with a loop.
- `tamper-calls`. It looks for the first call a code makes from
  straight pieces, in the kernel's own plan and in each function's
  (`reach`), and `reach` passes pieces, calls and branches and stops at
  a requirement or a loop. The kernel's own plan starts with a
  requirement and its one call is in the turn; function 0 makes no
  call. So `return`, `argument` and `result` find no call, `under` is
  of a function that starts with a loop, and `back`, of a function's
  last move before its JUMP, wrote nothing for function 0 (why was not
  looked into). Each kind asked for ends in "no tamper case of the kind
  ... could be written for this kernel".

What each would take, estimated from the code read, with nothing
written or run:

| | What | Where | Lines | What it adds |
|---|---|---|---|---|
| i | the first requirement's cases for a plan whose loop reads no table: the JUMPI made a JUMP, the REVERT made a JUMPDEST, a bit of the error's selector, an LT made an EQ | `corrupted` chooses by the first loop's kind and not by the word LOOP; a message that names what stopped it; two lines of the Makefile | 5 to 10 | no rule's first mutant: `forkValOk` and `revertOk` have these cases in `examples/babyjubjub` (`key-require`) and `examples/math`. Seconds to check, the mutant's table being honest only up to the first REVERT |
| ii | `return`, `argument` and `result` of a call made in a loop's turn | `reach` passes a requirement that holds (as `firstLoop` does, about 6 lines) and goes into a `.turns` loop at the state a turn starts from (the head's state, the pieces to its JUMPI, the side taken: about 12, as `tamperLoop` has for a table), with the loop's body as the nodes the turn is checked against (about 10); and the mutant's table checked in stretches (`tableProof`, which `tamper` uses and `tamperCalls` does not), about 10 | 30 to 50 | no rule's first mutant either: it is `callOk`, which `tower`, `twoHashes`, `blendTwice` and the others of `tests/control` have from a call in straight code. New would be that the call is in a turn. Each case holds a table of the whole 13.6 KB code: 10 to 20 s a case is a guess from the artifact's own file (37 s with all its checks), not measured |
| iii | the loop's own entry and exit where the turn calls: a state at the head said to hold other nodes, a state after the loop said to be other than its results (`entryOk`, `exitOk`) | `tamper-facts` given the plan writes these two for a loop of one piece (`roundsPlain`, `goldRounds`); it finds the loop by `firstLoop` too, and stops with the same message on this plan and on `tower`'s (both run, into a scratch file). `firstLoop` would give back a `.turns` loop's head and its steps to the exit, the turn's plan left aside | 10 to 20 | a first: no tamper case is of the entry or the exit of a loop whose turn calls, in `tower` either, whose call cases come from the call one function makes of another. Seconds on `tower` |

Neither i nor ii is a reason to write generator for one example: by the
rule a tamper case is for a rule of the checker, and each rule these
would reach has its mutant under `tests/` or in another example. iii
is the one with something to say, and belongs to `tests/control`'s
`tower`, which is small, before it belongs here; the checks are the
same two a loop of one piece has mutants for.

## A first user's path, 2026-12-08

The ten functions held out were all written by whoever built the tool.
Whether the documentation is enough for someone who did not was not
measured. Here one agent with no part in any of this (Claude Opus 5.5,
started with the task and nothing of the work before it) was given the
repository and a function, and told to carry it from Solidity to a packed
code: the Lean source, the code and its theorem, the comparison in revm,
`adder pack` and the forge files. Its files are under `.context/exp64/`,
which git ignores; it was told to change nothing else, to read nothing
else under `.context/` (where the ten are), and to keep a journal as it
went. The task as given is `.context/firstuser-given/TASK.md`; it names
no difficulty.

The function was chosen from three, each a `pure` function of a library
in use, none among the ten or under `examples/`. The gas is of the
library behind an external function, solc 0.8.34, via-IR, 500 runs
(`evmrun call`), measured before the choice:

| Candidate | From | Gas | In today's language | Chosen |
|---|---|---|---|---|
| `Exp64x64.pow(uint128 x, uint128 y, uint128 z)`, with `log_2` and `pow_2` | Yield Protocol, yieldspace-tv `850faa4` (GPL-3.0-or-later) | 5,796 to 9,651 on five inputs; 534 where `x` is zero | yes as written: about 240 tests in a line, each choosing one or two values, three requirements with no data, one division by an argument; no loop, no memory | yes: the one of the three that reaches ten thousand and is writable as it stands |
| `ABDKMath64x64.ln(int128 x)`, with `log_2` | abdk-libraries-solidity `5e1e7c1` (BSD-4-Clause) | 6,894 to 7,044 on four inputs | yes as written: a loop of 64 turns over two words with no branch, a signed argument | no: three tenths under the bar. It is the one that would try what the documentation says of a loop |
| `BancorFormula.generalLog(uint256 x)`, with `floorLog2` | bancorprotocol/contracts-solidity, tag `v0.6.36` (solc 0.6.12) | not measured | no as written: the loop of 127 turns tests in its body, and `floorLog2` has a `while` that ends on a condition | no |

Left out before the three: `PoseidonT4` of poseidon-solidity (an example
until `fb95700`, so its source is in the history); MiMC7 of circomlibjs
and Loopring's Poseidon (an example's nature, and no figure); kilic's
`mapToPoint` (some 1,300 products, and no deployment established). No
address of a deployment was looked up for any of the three: each is an
internal library, compiled into the contracts that use it.

What happened. The agent finished every stage. Its journal's stamps are
`date`'s, at the start and the end of each stage; the whole run was 5
minutes 22 seconds and 51 calls of its tools by the harness that ran it, on a
machine with a load average of 64 falling to 19. An agent reads ten files
in a minute, so these are no person's times: what carries over is where
it stopped and what it had to read.

| Stage | By its stamps | What it did | Stopped by |
|---|---|---|---|
| reading | 40 s | the README's "A kernel as an ordinary function" and "Run", `reader.md`'s head and "A choice between outcomes", then `examples/math` whole and `examples/calldata`'s `Sum.lean` | nothing; three things it found only in code (below) |
| the function | 45 s | 187 lines, 130 of them the two tables taken from the Solidity with `sed`; an ordinary function, each `if` a `choose`, solc's decoder as five requirements; `lake build` 3 s | nothing |
| the code and the theorem | 2 min 21 s | `adder lean` about 1 s, 7,422 B; `Gen`, then `lake build` 40 s (the proof file 38 s); `pow_bytecode (cd : Call) : Runs cd powCode (powChecked cd)`, axioms pinned; two tampered codes refused | `adder lean` refused the first source; written again once |
| the comparison | not stamped apart; begun while the proof built | the library behind an external function (5,485 B), 20,082 calls that agree in five kinds, and 82 more with a value sent; 5,082 through two contracts | `cap:` and `evmrun gas` (below); `evmrun cost` left failing |
| packing | 33 s with the end of the comparison | `evmrun deploy`, `adder pack`, a contract of its own and a test with fuzzing: six tests pass, the script runs | nothing |

Run again here from its Makefile, with the same results: `lake build`,
the six comparisons, `tamper`, `pack` (six tests and the script), and
`cost`, which fails as it wrote and passes with `path:any`. `git status`
was clean after it. It says it read nothing else under `.context/`; that
was not watched.

Where it was stopped, with the message:

| | Message | What got it past | Where the answer was |
|---|---|---|---|
| 1 | `[structured, shared] not emitted: operation 0: no stack arrangement within reach (spilling to memory is not implemented)`, then `structured: no copy of the kernel could be laid out` | `if x = 0` written as `if wiszero x = 0` with its sides exchanged: the test is then a computed word | `calls.md`, under "Not done: a branch on an argument word as it is", found by searching the notes for the message. The theorem states the function as rewritten |
| 2 | `thread 'main' panicked at evmrun/src/main.rs:199:82: cap: ParseIntError { kind: PosOverflow }` | a file of 5,000 lines of three random 128-bit words, made with `od` and `awk` | `evmrun/src/main.rs`: `cap:` is read as a `u64` |
| 3 | `thread 'main' panicked at evmrun/src/main.rs:767:17: execution reverted` (`evmrun gas` on a call that reverts) | `evmrun diff` on a file of one line, and its mean | nowhere |
| 4 | `MODEL: artifacts/pow.hex: 1 calls or loops differ from the model` / `MODEL:   no call that returns takes the costlier path, 8169 in the model` | nothing: left open | `path:any`, which `testing.md`, `calls.md`, `layout.md` and the head of `evmrun/src/main.rs` have and the README's line for `cost` and the message do not |

What it read code for, the documentation not saying: which files an
example is made of and in what order its Makefile's targets run
(`examples/math/Makefile`, `Gen.lean`, `Export.lean`); how the final
theorem of an ordinary function with an `Outcome` is stated
(`examples/math`'s `Statements.lean`); how Solidity's checks of a call
are written (`examples/calldata`'s `sumChecked`); `adder pack`'s
`--theorem` and `--statements` (`examples/mimc/Makefile`); when
`tamper-facts` applies (not found, and not run).

Gas (revm, Osaka; the baseline is the library behind an external
function, solc 0.8.34, via-IR, 500 runs; "from Solidity" is a contract
with the library compiled into it beside one that calls the code at its
address, the account cold). The figures are the agent's; the four rows
with arguments written out were run again here with `evmrun gas`, and
the means by its `make diff`.

| Path | Baseline, direct | Here, direct | Baseline, from Solidity | Here, from Solidity |
|---|---:|---:|---:|---:|
| an argument of 2^128 or more: reverts | 266 | 155 | 651 | 651 |
| `z` zero: reverts | 333 | 172 | 778 | 3,979 |
| `x` and `y` zero: reverts | 416 | 222 | 833 | 4,029 |
| `x` zero: returns zero | 463 | 268 | 1,078 | 4,567 |
| a value sent: reverts (the mean of 82) | 95 | 40 | | |
| `x` = 2^128 - 1, `y` = `z` = 1 | 9,492 | 7,700 | 9,559 | 11,999 (loses) |
| `x` = 1, `y` = 2^128 - 1, `z` = 1: returns zero past the logarithm (loses) | 4,022 | 5,947 | 4,380 | 10,246 |
| `x` = 1, `y` = `z` = 1 (loses) | 5,597 | 7,905 | 6,584 | 12,204 |
| `x` = 2, `y` = `z` = 1 (loses) | 5,564 | 7,910 | 6,553 | 12,209 |
| `x` = 0x123456789abcdef, `y` = 3, `z` = 7 (loses) | 7,477 | 7,764 | 8,027 | 12,063 |
| 5,000 random triples of 128 bits, the mean (loses) | 7,454 | 7,807 | 7,986 | 12,106 |

Called directly the code wins where the call reverts or returns early
and on the costliest inputs, and loses on the rest: 4.7% on the mean of
random arguments, and up to 48% where the baseline's branches are mostly
not taken. The baseline's cost goes with the bits that are set, 5,564
to 9,492 on the inputs above that reach `pow_2`; the code here is at
7,700 to 7,910 on all of them. Why was not looked into then, and is
below ("Why it loses to solc"). From Solidity it loses on every path
that computes: the library is compiled into its caller, and a call of
another contract costs more than this function saves. It is the README's
"Where it fits" from the other side: a function of some 8,000 gas does
not bury a call.

What the run does not say:

- anything of a person: the times are an agent's;
- anything of a loop, of a hash, or of a modulus: the function has
  none. `ABDKMath64x64.ln` would try the documentation of a loop;
- that the Lean function is the library: 20,164 calls agree, and no
  theorem says so. The theorem is `pow_bytecode`, of the bytes and
  `powChecked`, with `propext` and `Quot.sound`;
- that the documentation alone is enough: every stage went through by
  copying `examples/math` and `examples/mimc`, with the notes searched
  for a message. The README alone would not have done it.

To fix, from the journal; none done. Lines are estimated, from what is
named beside each:

| | What | Lines, estimated | Counted from |
|---|---|---|---|
| 1 | `adder lean`: where no arrangement is in reach at a branch on a call's word as it is, say that it is that branch and that a computed test is laid out (or lay it out: an optimizer change, not proposed here) | 5 to 10 | the one `format!` at `src/codegen.rs:1426`, with a test of the operation's kind |
| 2 | `evmrun diff`: `cap:` takes a word and not a `u64`, so that `cap:0:<2^128>` gives arguments of 128 bits | 3 to 5 | the `parse::<u64>` at `evmrun/src/main.rs:199` |
| 3 | `evmrun gas`: print the gas of a call that reverts, and that it reverts, where it panics | 3 to 5 | the four lines at `evmrun/src/main.rs:765` |
| 4 | `evmrun cost`: the message for no call on the costlier path names `path:any`; the README's line for `cost` lists it | 2 and 2 | `evmrun/src/main.rs:608`, the README's "Run" |
| 5 | The README's line for `adder pack` lists `--theorem` and `--statements` | 2 | the README's "Run" |
| 6 | The interface's comment on a parameter: "No decoder checks it" was read as "nothing checks it" of a source that requires the range. Say that Solidity's decoder is not in the code and the source's requirements are | 3 to 6 | the three strings of `parameter_note` in `src/pack.rs` |
| 7 | A page on starting an example: the files and what each is for, the order of a Makefile's targets, when `tamper-facts` and `tamper-calls` apply, `path:any`, how inputs of a width are made, how Solidity's decoder is written as requirements | 40 to 60 of documentation | what the agent wrote to have one: 50 lines of Makefile, 29 of Lake package and the two runners, 39 of `Statements.lean`, 23 of baseline, 68 of `pack/` |
| 8 | A frame to copy (Makefile, Lake package, `Gen.lean`, `Export.lean`, the skeleton of `Statements.lean`) | about 130 if built | the same files. Not shown to be needed: copying `examples/math` took the agent under a minute, and 7 would say which example to copy |
| 9 | Solidity's decoder checks as functions of the library (no value, the data's size, a `uintN` below its bound) | 10 to 20 of Lean | `powChecked`'s five requirements. A decision first: they would be names a theorem's reader must read |

Met at the first attempt and not a matter of words: a branch on an
argument word as it is (`if x = 0` on `cd 4`) is not laid out. The source
was rewritten to pass, which the rules allow (it is not for gas) and the
theorem then states. `calls.md` had it as not done, and has it as
built since (2026-12-08, below).

### Fixed from the list, 2026-12-08

1 to 7 are done, 8 is not, and 9 is a design.

| | What was done | Seen on |
|---|---|---|
| 1 | The message says what the operation reads and where it lies: `operation 0: no stack arrangement within reach: it reads a value that is not among the 2 on the stack (spilling to memory is not implemented)`, or `what it reads lies up to 65 deep among the 65 values on the stack`. It does not name the branch: the place that fails lays out operations and knows no kernel. 8 lines of `codegen.rs` | the first source (`out/Pow.attempt1.lean`), whose two copies give the two |
| 2 | `cap:<word>:<n>` takes a word, decimal or `0x` and hex | 2,000 triples below 2^128 by three `cap:`s: mean 7,444 and 7,791, where the file of 5,000 gave 7,454 and 7,807 |
| 3 | `evmrun gas` prints the gas of a call that reverts with `err=` and why after it, as `call` does; `evmrun prof` profiles such a call and says so on its first line. Both panicked | `z` zero: `172 err=execution reverted`, and `333` for the baseline, the figures of the table above |
| 4 | The message ends `give inputs that take it, or 'path:any' where none can` (backticks in the tool's text); the README's line for `cost` lists `[path:any]`, and its line for `diff` the `[value:<n>]` it lacked | `make cost` of the trial |
| 5 | The README's line for `adder pack` lists `[--theorem <name>] [--statements <file>]` | |
| 6 | A parameter's comment ends `Solidity's decoder is not in the code: what the code tests of it is what its source requires, no more and no less.` | the three forms, one asserted in a test |
| 7 | `docs/starting-an-example.md`, 155 lines, pointed to from the README's "Run": the files and what each is for, the Makefile's targets in order, the final theorem with `Returns` and with `Runs`, the decoder's checks as requirements, a branch on a word of the call, the three kinds of tamper file and when each applies, inputs of a width and `path:any` | not tried on a second agent |
| 9 | Designed in `language.md`, "Solidity's decoder as names of the library": a file of its own and not `Plain.lean`, ten names that are words given to `.require`, a kernel under `tests/` with every type beside solc as what confirms them, five sources that would be written again to the same bytes | not built |

Every code of the 64 the `regen` targets write came out of the binary
with 1 as the bytes kept (`cmp` of each; `examples/` and `tests/`, 14
directories).

### The branch on a word of the call, laid out, 2026-12-08

What stopped the first attempt is built (`calls.md`: a branch on a word
of the call as it is; 6 lines of `structured.rs`, nothing under
`formal/`). Every file the `regen` targets write is as it was, 317 of
64 codes.

- The first source (`out/Pow.attempt1.lean`, `if x = 0`), refused
  before, is 7,421 B and 8,159 gas in the model; its theorem builds in
  41 s with the axioms pinned, two tampered codes are refused, and the
  six comparisons agree with the baseline, each call at its model's
  price. 5,000 triples of 128 bits: 7,795 on average, where the source
  written around it is 7,807 and the baseline 7,454. It still loses on
  the average and on the paths the table above marks, by 12 gas less
  on each.
- The source written around it builds to the bytes it had.
- No kernel under `tests/` branched so then; `pickWord` of
  `tests/control` does since (`calls.md`).

### Why it loses to solc, 2026-12-08

Looked into and nothing built (`layout.md`: where the first user's
`pow` loses to solc, with the counts by stage, the candidates and each
call under each). The source written around the branch is the one
measured, 7,422 B.

- The arithmetic is the same: 81 MULs in both codes on the call
  compared (`x` = 0x123456789abcdef, `y` = 3, `z` = 7). All that is
  lost is what a step pays to choose: 194 JUMPIs for 131, 92 JUMPs for
  60, 239 SWAP1s for 108.
- The first cause is this function's among those held out. A step of
  `log_2` chooses two values on one test, and the code has two branches
  where solc's has one: 63 JUMPIs of the 63. The layout with one
  branch is built by the optimizer, 6,682 B and 6,553 gas in the model
  for 7,422 B and 8,169, and dropped: whether a way through it is
  dearer is told by walking every way, and 121 tests that do not
  decide each other are 2^121 ways.
- The second is the tick's (tick 0, 861 for 619). A step with nothing
  to do pays a jump over the side that computes: 34 gas a clear bit of
  `pow_2` and 38 a set one, where solc's pays 23 to 29 and 55 to 61.
  So this code's gas hardly follows the arguments and solc's does, and
  the paths lost are those where few steps have something to do.
- With the comparison left out in a scratch copy of the optimizer, the
  code the checker has not seen is at 6,111 on the 5,000 triples
  (0.820 of the baseline's 7,454, where the code built is 1.047), and
  two of the five calls named above still lose: `x` = 1, `y` = `z` = 1
  at 5,881 for 5,597 and `x` = 2 at 5,865 for 5,564.
- Four candidates are in `layout.md` with what each is estimated to
  take and what was measured of it: a comparison that does not walk
  (A), the turned test of a side that holds no code (B), a value named
  where it lies (C), and the flag there already (D). Of the functions
  held out before, A changes none, B is the tick's (measured there on
  2026-12-07: the mean 900 to 834, the costliest 934 to 964), C makes
  `LogExpMath.pow` 73 B smaller and 38 to 105 gas cheaper on its three
  means and leaves the tick and `expWad` as they are.

### The comparison put right, 2026-12-08

Of the four candidates, A is built (`layout.md`: two layouts compared a
test at a time) and B and D are not put in. The function's code, from
the source written around the branch, is then 6,682 B for 7,422: the
bytes the scratch copy gave. On the 5,000 triples it is at 6,111, 0.820
of the baseline's 7,454, where it was 1.047. Two of the calls named
above still lose to solc, `x` = 1, `y` = `z` = 1 at 5,881 for 5,597 and
`x` = 2 at 5,865 for 5,564. The theorem, the tampered codes and the six
comparisons were run again on it. Every code kept is the bytes it was,
and `bitPairs` of `tests/control` is the kernel that holds the path:
the binary before gives it 640 B and this one 488 B.

### The first user's function brought into `examples/`, 2026-12-08

`examples/exp64`, after the comparison was put right and a value named
where it lies (`layout.md`): the function as first written, `if x = 0`
on the argument, which is laid out since `calls.md`'s change.

- The source was written by the agent and is as it wrote it. It was
  read against the Solidity statement by statement here, and the three
  tables compared with the library's by a script that takes the
  constants out of both in order (7 steps, 57 bits, 57 factors: the
  same). Where it leaves the library's shape is in its
  `Statements.lean`: `log_2`'s own requirement that its argument is
  not zero is not in `log2`, which `pow` calls only where it is not;
  an `if` that assigns is a `choose`; a `uint128` narrowed is a word
  masked; the steps are folds over tables.
- The baseline is the library's two files, unchanged
  (GPL-3.0-or-later, `architecture.md`), behind one external function,
  and `Asks`, a contract that calls the code at an address.
- The code is 6,505 B, 6,217 gas on the model's costlier path, which
  no call found takes (`path:any`: one way of 2^121). The theorem,
  four tampered copies (two of the code, two facts), six comparisons
  (5,512 with the edges of a `uint128`, 512 of them; words of every
  size; small numbers; 5,000 triples a `uint128` holds; a value sent;
  5,512 asked from Solidity), the cost check and `pack` (six tests
  and the script) are its `check`: 38 s the first time, the largest
  process 2.20 GB (the proof file).
- Called directly it is at 5,764 on 5,000 triples where the library is
  at 7,448, and no call of them costs more. The five calls of the
  table above: 6,097, 3,587, 5,545, 5,529 and 5,837, for the library's
  9,492, 4,022, 5,597, 5,564 and 7,477. Asked from a Solidity contract
  it is 8,985 on the mean and dearer on 4,999 of the 5,000: the
  README's "Where it fits" has the rows.
- The source written around the branch would be 6,479 B and 5,735 on
  the same kind of triples (`layout.md`), 26 B and some 30 gas less.
  The example keeps the source as first written: no source is
  rewritten for gas.
- `make check`, one run each under a watch that samples every process
  (seconds, and the most one process held): 473 s and 2.82 GB before
  the example, on a machine doing other work, and 336 s and 2.58 GB
  with it. The two runs before those, with no change to what is
  checked but two kernels of `tests/control`, were 324 s and 376 s:
  the example's own check is within what two runs differ by.

## A Circle STARK verifier, held out, 2026-12-08

The third round, with the tool at `4e5ffd8` and by the rules of the
rounds before: `Lang.lean`, `Plain.lean`, `Evm.lean`, `Check.lean` and
`src/` not touched, the source received not changed, everything under
`.context/heldout/stwo/` and nothing of it in the repository. The source
is `stwo-solidity` at `d4c84ee`: StarkWare's Stwo verifier in Solidity
and Yul, three verifiers (`Poseidon2TornadoVerifier`,
`TinyVmPoseidon2TornadoVerifier`, `TinyVmBlake2bTornadoVerifier`), each
with an evaluator of its constraints at an address of its own, and a
pool whose tree hashes with `Poseidon2M31.hash2`. The baseline is the
project's own build: solc 0.8.36, via-IR, 500 runs, cancun. Every heavy
run was alone, under a watch that kills a process at 4 GB and is not
run again higher; where a probe names a lower limit, it was set lower.

### Where the baseline's gas goes

Measured in revm (Osaka) by a profiler written for the round
(`tools/prof`: a crate over `evmrun`'s revm that gives each
instruction's gas to a contract, to the source function solc's source
map names, and to a stretch of `verify` cut at source lines), on the
proofs of the project's fixtures. Execution gas of the outermost call,
without the transaction's 21,000 and its calldata.

| Stretch of `verify()` | Poseidon2Tornado | TinyVmPoseidon2 | TinyVmBlake2b |
|---|---|---|---|
| start: decoding, the channel's first words | 36,631 | 61,571 | 79,207 |
| evaluator, the call: calldata built, CALL, the 88, 190 or 261 words copied back | 23,942 | 40,239 | 57,059 |
| evaluator, its body | 519,163 | 731,911 | 799,868 |
| setup | 1,806 | 2,337 | 2,410 |
| commitments, the channel, the nonce, the queries | 75,145 | 70,537 | 142,903 |
| Merkle paths of the trace | 278,780 | 394,255 | 577,006 |
| quotients | 955,027 | 1,423,863 | 1,770,778 |
| FRI | 440,074 | 499,813 | 1,841,732 |
| all | 2,330,568 | 3,224,526 | 5,270,963 |
| forge's figure, the same build | 2,347,084 | 3,252,565 | 5,340,598 |
| the project's README | 2,347,062 | 3,252,543 | 5,340,554 |

- Corrected the same day: the first table cut a stretch where a
  function's label first ran, and solc had moved instructions of
  `verifyDecommit` ahead of the quotients, which gave quotients 543,133
  and FRI 850,805 for the first column. The rows above are cut at the
  lines of the calls in `verifyMultiPointValues` (609, 614, 639), and
  a cut at `_verifyLayerCommitAndRebuild` agrees with them. The gas by
  function below does not depend on the cut.
- Each evaluator called directly with the calldata its verifier sends
  costs what its body costs inside: 519,163, 731,911 and 799,868.
- The channel is small: 3,710, 5,481 and 8,668 in the functions of
  `KeccakChannel`; every KECCAK256 of a run together 36,234, 49,140 and
  84,420, most of them Merkle's.
- forge's figures are 22 to 44 above the README's and 0.7% to 1.3%
  above revm's execution gas: forge counts a call from its test
  contract. The README is the project's own forge run of another day.
- `hash2`: 35,801 in forge's test, as the README has it. `deposit()` as
  a transaction of its own costs 926,137 the first time and 888,997 the
  second, of which the 20 hashes are 698,517 (75.4%), 34,926 a hash.
  The README's 833,321 is forge's, in a test where the constructor has
  warmed the slots in the same transaction.

### What of it the language holds

Every function of `src/` was read once (22 files) and classed by what
stops it first. The gas beside a class is the run's gas in the
functions of that class, so the classes of a column sum to its `all`.

| Class | Functions | Poseidon2Tornado | TinyVmPoseidon2 | TinyVmBlake2b |
|---|---|---|---|---|
| E: an evaluator. A straight line: every loop has a count written in the source, memory holds values at places fixed in the source | the three evaluators, `Poseidon2OodsLib`, `TinyVmAir` | 519,163 | 731,911 | 799,868 |
| W: arithmetic that can be written as it stands | `M31`, `CM31`, `QM31` but the two batch inverses; the index and point formulas of `CircleDomain`; `packSampleSpec`; the canonical checks | 391,783 | 590,960 | 827,807 |
| T: a table read at a number | `indexToPointFast` (128 points, 8 windows of 16) and what wraps it | 51,399 | 51,573 | 96,974 |
| A: arrays in memory as long as the proof says | `MerkleVerifier`, `CircleFriFold`, `CircleFriVerifier`, `PcsQuotients`, `PcsVerifier`, the two `batchInvInPlace`, `_readSampledValues` | 1,069,977 | 1,433,548 | 2,900,634 |
| C: the channel | `KeccakChannel`, `_drawOodsPoint`, `_initWithdrawalChannel` | 4,030 | 5,792 | 8,979 |
| G: `verify` itself and the code solc writes outside a function (allocation, bounds, ABI) | | 294,216 | 410,742 | 636,701 |

The rows that carry the gas, Poseidon2Tornado's run (the other two in
`log/verify-*.prof`), with every wall of each:

| Function | Gas | Walls |
|---|---|---|
| `MerkleVerifier._verifyInPlacePtr` | 341,264 | arrays of the proof's length compacted in place; a loop that ends on a condition (`break` when the witness runs out); a branch in the loop (a sibling paired or not) |
| `PcsQuotients.computeMultiPointFriAnswers` | 208,496 | arrays; branches and reverts in loops; a loop with `break`; tables read at numbers computed |
| `CircleFriFold.evalLinePolySwar` | 204,388 | a basis of the last layer's length built in memory, read and written at places computed; the count is the proof's |
| `QM31.mul`, `mulWithConjDiff`, `add`, `sub`, `foldPair` in the verifier | 328,809 | none of their own: class W, spent inside the loops of class A |
| `PcsQuotients._dotContiguous8Swar` | 86,916 | a loop with `break` on a value not canonical; a table at a running place |
| `_addSampleToBatch`, `_findOrAddBatch` | 89,718 | arrays written at a place the data chooses; a loop that returns early |
| `CircleDomain.indexToPointFast` | 50,955 | the table; a loop that ends when the index is 0 (eight turns at most, so a count can be written) |
| `CircleFriVerifier._rebuildEvals` | 22,148 | arrays; a loop that groups while a condition holds; `break` |
| `PcsVerifier._sampleQueryPositions` | 22,769 | a loop until enough are drawn; an insertion sort |
| `M31.batchInvInPlace`, `CM31.batchInvInPlace` | 23,695 | an array of the proof's length, written forward and read backward |
| `KeccakChannel.drawTwoSecureFelts` | 1,521 | a loop that ends when a draw is accepted |
| the evaluator, `QM31.mul`, `add`, `sub` | 217,927 | class E |
| the evaluator, the three linear layers of `Poseidon2OodsLib` | 124,534 | class E |
| the evaluator, code outside a function | 85,386 | class E |

Gas by wall. A function is counted under every wall that stops it, so
these overlap and do not sum to the run:

| Wall | Poseidon2Tornado | TinyVmPoseidon2 | TinyVmBlake2b |
|---|---|---|---|
| an array in memory as long as the proof says | 974,044 | 1,259,650 | 2,565,008 |
| a branch or a revert in a loop's body | 712,092 | 1,037,979 | 1,666,093 |
| a loop that ends on a condition | 692,516 | 957,965 | 1,460,625 |
| a table read at a number computed | 352,083 | 544,519 | 810,357 |
| a struct in memory handed between functions, and no other wall (the channel's two words) | 632 | 776 | 856 |
| a hash of a length the call gives (`mixFeltsCalldata`) | 1,557 | 2,143 | 4,734 |
| a precompile | 0 | 0 | 0 |

Which of `memory.md`'s three shapes each needs:

- Class E needs none of them in the language. Its memory is values at
  fixed places, which a kernel holds as values. What it needs is of the
  reader and of the optimizer: below.
- Class T is shape 1, `sel`, with the loop written as eight turns:
  51,399 gas of 2,330,568 as its own, and every function that maps an
  index to a point waits on it.
- Class A is shape 3 with one thing more: shape 3's array has its
  length in the kernel, and these have the proof's (the number of
  queries left after duplicates, the last layer's length). A bound is
  in each verifier's configuration, so an array of the bound's length
  with a count beside it would do; that is not designed. Shape 3 alone
  takes none of them.
- Shape 2 (a loop's state at fixed places) takes nothing here on its
  own: no loop of this verifier has a state past the stack and nothing
  else in its way.
- The precompile (0x09, BLAKE2 F) is only in the Blake2b pool's
  `_hash2`, which no `verify` reaches. It was not measured.
- Outside the language whatever is done about memory: storage and
  events (the pool), `chainid` (242 gas), the call to the evaluator.

So of a `verify`, 22% (519,163 of 2,330,568), 23% and 15% is an
evaluator, which the language holds; 16% to 18% more is arithmetic it
holds that is spent inside loops it does not; and the rest waits on
arrays of the proof's length with branches in their loops, which is
more than shape 3.

### `Poseidon2M31.hash2`

Written as the mathematics (`formal/Stwo/Hash2.lean`): the permutation
of 16 residues modulo 2^31 - 1 in four groups of four, the feed-forward,
and word operations only to take the eight limbs of each word and to
pack eight again. The modulus is the kernel's. The round constants are
generated from the Solidity file.

What was written again, and what the tool refused:

| | What | Said | Then |
|---|---|---|---|
| 1 | The first source held the state as a `List Nat` | no message: `lake build` of the reader passed 4 GB after 21 s and was killed (4.2 GB); one layer and one round alone, the same after 14 s (4.1 GB) | the state as a tuple of four tuples with `let` for each value, the idiom of `examples/poseidon2`: read in 9 s, 2.44 GB. Which of the list or the unnamed values is the cause was not isolated: the probes that would say were killed at limits set lower (1.5 to 2.5 GB) |
| 2 | `adder lean` with the default flags, 40 s, 1.18 GB | `[structured, shared] not emitted: operation 54: no stack arrangement within reach: what it reads lies up to 21 deep among the 21 values on the stack (spilling to memory is not implemented)`, `[structured, as written] not emitted: operation 54: ... up to 17 deep among the 19 values on the stack ...`, `structured: no copy of the kernel could be laid out` | `--spill 1000`, a flag that exists: the values read most are kept in memory. 24, 48, 96, 400 and 700 are refused at operations 76, 76, 362, 673 and 2,021; 1,000, 1,400, 2,000 and 3,000 give the same bytes |

A state of 16 residues is past the stack's reach, as `layout.md` has it
for a quintic product; `--spill` holds only for a kernel with no loop,
no `ite` and no function, which this is.

Built: 2,475 nodes, 17,524 B, 36,000 gas on the model. `adder lean`
35 s and 0.90 GB, `Gen` 9 s and 1.32 GB, the proof file 276 s and
3.39 GB, the tampered copies 17 s and 1.33 GB to write and 6 s and
1.69 GB to refuse (two of the code, 13 facts). The theorem is
`hash2_bytecode : Runs cd hash2Code (hash2Checked cd)` for every call,
with `propext` and `Quot.sound`.

| | Baseline | Ours | |
|---|---|---|---|
| called directly, 5,000 pairs of canonical words | 40,420 (the library behind an external function written here, 2,549 B) | 36,000 (17,524 B) | 0 calls dearer |
| the same, 1,132 pairs with 0, P - 1, P and 2^32 - 1 in a limb | agree | agree | |
| the same, 5,000 pairs of any words | agree | agree | |
| a value sent, 200 | reverts, 98 | reverts, 25 | |
| one hash asked by a Solidity contract | 40,420 (the library inside the contract that asks) | 39,010 | |
| one hash inside the pool, the gas in the hash's own code | 34,926 | 36,000 | **loses** |
| `deposit()`, 20 hashes, the first | 926,137 | 930,355 | **loses by 4,218** |
| `deposit()`, the second | 888,997 | 893,209 | **loses by 4,212** |
| code | 7,192 B, the pool with the hash in it | 3,726 B and 17,524 B | **loses** |

- The pool that asks is the project's with `_hash2` a STATICCALL to
  our code; the roots it stores are the baseline's.
- A limb that is not canonical: the baseline computes on the limb's
  residue, as the Lean function does, and no input was found where the
  two differ. The theorem says what the code returns on every word; that
  the Lean function is the Solidity one is these runs and nothing else.
- Inside the pool the Yul pays no call and works on packed words.
  Ours is 1,074 more a hash in its own code and the pool around it
  17,265 less over the 20 (210,355 for 227,620: what solc writes
  around the library's hash is not counted in the 34,926), which
  leaves the 4,218, 211 a hash. Against the hash behind an external
  function it is 11% under.

### `Poseidon2TornadoOodsEvaluator.checkOodsAndBuildSpecs`: not read

Written whole as an ordinary function of the call
(`formal/Stwo/Oods.lean`, 320 lines): the decoder's requirements, the
count of 128, the two canonical digests, the vanishing value, the
constraints in Solidity's order over elements of four residues, the
comparison, and the 90 words returned. It runs as Lean: against the
baseline on 116 calls (the fixture's calldata and changes of it, each
revert at least once), 84 are the same to the byte of the return or
the revert data.

The 32 that differ all have a sampled value or the point that is not
four limbs below P in its low 128 bits (bit 128 set, a limb with P
added): the baseline reverts with `OodsMismatch`, or computes with what
it finds, and the Lean function takes residues and returns. `verify`
checks every such word before it calls, so no call from the verifier
differs; a call from elsewhere may. That would stand in the
`Statements.lean`.

What was expected to stop it, written before the attempt:

| | Expected | Found |
|---|---|---|
| 128 values held long | not the load: they are calldata words, read again where used, as the Honk relations' 77 | not reached |
| the state | 64 residues and more computed and alive at once (four states of 16 elements): `--spill`, which a straight line allows | not reached |
| 90 words returned, `QM31[]` read at an offset computed, four errors | in the language | they are: the Lean function runs and the reader's first step takes them |
| reading | the risk: `hash2`'s 2,006 bindings took 2.44 GB | this is where it stopped |

The reader does not read it within 4 GB:

| | Run | Result |
|---|---|---|
| 1 | `plain_kernel checkOods`, 21 s, 1.76 GB | `failed to compile definition, consider marking it as 'noncomputable' because it depends on 'checkOods.read', which is 'noncomputable'` and `(deterministic) timeout at «LCNF compiler», maximum number of heartbeats (200000) has been reached` |
| 2 | the same with `set_option maxHeartbeats 4000000` | killed past 4 GB after 48 s (4.12 GB), no message |
| 3 | probe: the reader's first definition alone and not compiled (`noncomputable def … := reify% checkOods`) | passes, 14 s, 1.36 GB |
| 4 | probe: what `plain_kernel` declares after it, by hand and nothing compiled (`kernel_rfl` for the link, the kernel, `checked`, the outcome), limit 3.5 GB | killed after 14 s at 3.42 GB, no message; its first heavy statement is the link |

Counted in the reader's term (a probe that walks it, each subterm
once): 20,120 bindings, of them 10,036 sums, 6,628 products, 1,976
negations, 2,128 word operations, 125 reads of the call's data, and 11
requirements. `hash2` is 2,006 bindings by the same count.

Corrected the same day, from runs at 8 GB and once at 12 GB
(`../archive/stark-verifier.md`, the reader): the compiler is not what takes the
memory. `f.read` compiles in 31 s and 2.39 GB once the heartbeats are
lifted; run 2 above died later, in the link, which takes 11.22 GB and
65 s; and `f.checked` was not done after 690 s. What follows was
written before those runs.

The cause is not the language and not the function's shape: following
the function takes 14 s. Two steps after it are each as large as the
body and are done in one piece. `declare` (`Read.lean`) makes `f.read`
a compiled definition, to evaluate the modulus and `Prog.checked` in
the elaborator, and Lean's compiler does not finish a literal of
20,120 bindings; and `f.link`, one `kernel_rfl` that unfolds the whole
body against the function, passes 3.4 GB in 14 s. `hash2`'s 2.44 GB
for a tenth of the bindings is the same cost seen from below.

What a fix would take, and from what it is counted:

- Not compiling `f.read`: the modulus from the term and `Prog.checked`
  left to the kernel, which `f.checked` does already. About ten lines
  of `declare`, counted from the two `evalExpr` there. Probe 4 says it
  is not enough.
- The link in pieces. `kernel-check.md`'s first rule, never one
  `decide` over a whole run, is kept by every generated file and not
  by the reader. The reader has the piece already: a `@[plain_fn]`
  function is read once and linked on its own. What is missing is the
  written-out kernel made from those links by a theorem instead of
  read again whole (`f.placed`, of which `Read.lean`'s head says that
  reading it "costs what a kernel of its size costs"). Not designed
  and not counted in lines: `Read.lean` is 1,000 lines and the
  functions' part of `Expr.lean` is what it would extend.
- Then the optimizer, estimated from `hash2`'s artifact and not
  measured: at `hash2`'s 8.7 B and 18 gas a binding, written out the
  evaluator is some 175,000 B and 360,000 gas, against the baseline's
  7,659 B and 519,163. 175 kB is seven times what a contract may hold
  (24,576 B), so the straight line that `--spill` allows is no path
  for it at any memory. The path is the kernel with its functions
  kept (the product of two elements, the linear layers) and the
  state's values in memory across the calls, which `--spill` refuses
  today (no function). That is the optimizer's side of `memory.md`'s
  shape 2 without a loop. Whether the checker's rules for memory and
  for a call take it was not read and not tried.
- Not tried: `checkOods` with the product marked `@[plain_fn]` and
  `plain_kernel checkOods called`. It needs the product stated on
  eight numbers, and its kernel has functions, so `--spill` would be
  refused and the default laid out with 64 values alive would be
  refused as `hash2`'s was. Both are expected, not measured.

Nothing after the reader was run: no `adder lean`, no theorem, no
comparison of code, no `verify()` with our code at the evaluator's
address. The evaluators of the two TinyVm verifiers were to be judged
only if this one built. From the baseline alone: 219 and 291 sampled
values for 128, bodies of 731,911 and 799,868 gas for 519,163, code of
16,906 B and 16,454 B for 7,659 B; at the same bindings a gas, some
28,000 and 31,000 bindings, further past the same two steps.

## `make check` by stage, and `tamper` run only on a change, 2026-12-09

`make check` was timed a stage at a time: the root's `build`, `test`,
`lean` and `opcodes`, then each directory's stages in the order of its
`check:` line, each alone under a watch of its memory, with
`LEAN_NUM_THREADS=3` (a script outside the repository that runs `make
-C <dir> -o <earlier stages> <stage>`; the times are whole seconds of
wall clock, the peaks the largest process and the largest sum of the
stage's processes). Three cases, each before and after the change
below: nothing changed since the last `make check`; one artifact
rebuilt (`make -C examples/mimc regen`, 37 s and 30 s, which gave the
same bytes); one declaration added to `formal/Adder/Sound.lean`
(after: taken out again).

| Case | All | `lean` | `tamper` | `diff` | `cost` | The rest | Peak, group (MB) |
|---|---|---|---|---|---|---|---|
| nothing changed, before | 416 | 9 | 285 | 66 | 29 | 27 | 2,839, 2,898 |
| nothing changed, after | 126 | 10 | 8 | 59 | 25 | 24 | 1,090, 1,149 |
| an artifact rebuilt, before | 404 | 7 | 275 | 64 | 27 | 31 | 2,717, 2,775 |
| an artifact rebuilt, after | 144 | 7 | 9 | 68 | 28 | 32 | 1,068, 1,126 |
| a library declaration, before | 1,007 | 624 | 264 | 65 | 27 | 27 | 3,025, 5,292 |
| a library declaration, after | 1,053 | 642 | 287 | 69 | 28 | 27 | 2,956, 4,999 |

Seconds, by directory:

| Directory | Unchanged: all, of it `tamper` | After | An artifact rebuilt | After | A library declaration: all, of it `lean` | After | Largest peak, group (MB) |
|---|---|---|---|---|---|---|---|
| the root (build, test, lean, opcodes) | 6, 0 | 3 | 4 | 4 | 37, 35 | 33 | 2,132, 2,273 |
| `tests/control` | 66, 58 | 6 | 63 | 7 | 83, 17 | 77 | 1,858, 4,239 |
| `tests/do` | 39, 22 | 16 | 38 | 19 | 80, 44 | 78 | 2,484, 4,223 |
| `tests/hash` | 14, 12 | 2 | 14 | 4 | 21, 7 | 23 | 1,633, 4,025 |
| `tests/meaning` | 1, 0 | 1 | 0 | 0 | 1, 1 | 2 | 58, 62 |
| `tests/straight` | 22, 20 | 3 | 21 | 3 | 29, 10 | 32 | 1,683, 4,702 |
| `examples/algebra` | 22, 21 | 2 | 23 | 3 | 29, 8 | 33 | 1,560, 4,409 |
| `examples/babyjubjub` | 22, 7 | 14 | 23 | 19 | 26, 5 | 29 | 749, 1,925 |
| `examples/calldata` | 17, 14 | 3 | 11 | 3 | 17, 5 | 23 | 1,639, 4,193 |
| `examples/exp64` | 8, 6 | 4 | 9 | 4 | 43, 34 | 45 | 2,400, 2,463 |
| `examples/imt` | 29, 2 | 24 | 26 | 25 | 130, 100 | 135 | 3,025, 3,095 |
| `examples/math` | 26, 22 | 3 | 20 | 4 | 43, 23 | 53 | 2,116, 3,421 |
| `examples/merkle` | 14, 11 | 5 | 14 | 4 | 19, 5 | 20 | 1,676, 4,094 |
| `examples/mimc` | 14, 8 | 4 | 11 | 6 | 81, 69 | 86 | 2,799, 2,868 |
| `examples/poseidon` | 21, 16 | 4 | 16 | 3 | 91, 77 | 98 | 2,966, 3,028 |
| `examples/poseidon2` | 11, 8 | 4 | 12 | 3 | 70, 58 | 68 | 2,557, 2,620 |
| `examples/sphincs` | 28, 5 | 24 | 38 | 29 | 80, 50 | 74 | 2,832, 2,899 |
| `examples/starknet` | 56, 53 | 4 | 61 | 4 | 127, 76 | 144 | 2,839, 5,292 |


What the first three rows said: with nothing to build, two thirds of
`make check` is `tamper`, which wrote every mutant again and had Lean
refuse each, whatever had changed. A change to the library costs ten
minutes of `lean`, most of it the five examples whose source the
reader reads again (`imt` 100 s, `poseidon` 77, `starknet` 76, `mimc`
69, `poseidon2` 58). And lake rebuilds what imports a module only
where the module's compiled form changed: a comment added to
`Sound.lean` cost 4 s of `lean` and nothing after it (that run was
stopped once this showed, and the case run again with a declaration).

**The change.** `tamper.mk`, at the root, included by each of the 16
Makefiles with a tamper recipe; the recipe is now `tamper-run`, as it
was. `make tamper` hashes what a run reads, names and contents: the
directory's `artifacts/`; every Lean file, toolchain file and lake
file of its package and of each package its lakefile requires by a
path, the library with `Gen` among them, less what lake built; the
mutants as the last run wrote them; the Makefile and `tamper.mk`. It
runs `tamper-run` unless the hash is the one in `out/tamper.sum`,
which is removed before a run and written after one in which every
mutant was refused. `make tamper-run` runs it whatever the hash.
Nothing of a check is taken out or made weaker: where an input
changed, every mutant of the directory is written and refused again.

Shown in `tests/hash`, `make tamper` each time:

| After | Result |
|---|---|
| nothing | skipped, 0 s |
| a line added to a mutant's file (`Chain3Tamper.lean`) | run, 13 s |
| a mutant's file removed (`Climb8Tamper.lean`) | run, 13 s |
| a comment added in `formal/Adder/Gen.lean`, and taken out | run, 21 s and 17 s |
| a comment added in `formal/Adder/Frame.lean`, and taken out | run, 23 s and 23 s |
| a byte added to `artifacts/chain3.facts`, and taken out | run, 17 s and 13 s |
| an artifact's file touched, its bytes the same | skipped, 1 s |

The last three rows of the first table follow from that: with nothing
changed 416 s is 126 s; an artifact rebuilt to the same bytes runs no
mutant again (144 s; one rebuilt to other bytes runs its directory's,
8 s for `examples/mimc`); a library change runs every directory's, as
it must, and is as it was (1,053 s against 1,007 s, the difference
within what two runs differ by: `starknet`'s `lean` was 76 s and 94
s).

What the hash does not see: a `lean` or `lake` binary replaced under
the same toolchain name; and it is no finer than a package, so a
library file no mutant imports runs every directory again too.

**Proposed, not built.**

- *Two directories at once.* With nothing changed the 16 directories
  are 123 s after the change, the longest 24 s: two at once is about
  65 s, and the group's peak the two largest together, about 1.3 GB.
  After a library change they are 1,020 s, the longest 144 s: two at
  once is about 520 s, and the group's peak is the sum of two of the
  `lean` stages that lake already runs in parallel, 5.3 GB and 4.7 GB
  measured alone, about 10 GB at worst under the limit of 12. It is
  `make -j2` over the directories with lake's threads as they are;
  what it changes is the rule of one heavy process at a time, and
  each directory's `lean` first builds the library, which two would
  race for: the root's `lean` stays ahead of both.
- *Four optimizer runs at once.* The rerun of every graph was 1,578 s
  with a peak of 2.2 GB, one process at a time, the processes single
  threaded. Four at once is bounded below by the longest kernel and
  is about 400 to 500 s if the kernels fall evenly (they were not
  timed one by one in that run: estimated), with a group peak of at
  most four times 2.2 GB, 8.8 GB, and more likely 5 to 6. The builds
  are independent; the output of each is the same bytes.
- *The 43 s of `hash2`'s first try.* The order as written is searched
  until the search gives up, and only then is the kernel laid out
  with values sent to memory. A test before the search that the first
  cannot succeed: the values alive across some operation, in the
  order as written, are more than a stack reaches (17 with the
  operands above them), which is one pass over the kernel. Where it
  holds the first try is skipped and the build is the same bytes;
  where it does not, nothing changes. 40 to 60 lines of
  `structured.rs`, estimated; saves the 43 s.
- *A new rule in a module of its own.* An artifact's file imports
  `Adder.Loop`, its source, `Adder.Refine` and, where it calls,
  `Adder.Call`. A rule added to one of those rebuilds every artifact:
  the 642 s above. In a module that only the artifacts using it
  import (the generator adds the import where the rule is used),
  adding or changing the rule rebuilds that module, `Gen`, and those
  artifacts: the `lean` column falls to the root's 35 s and the users'
  own, and what is left is `tamper`, about 290 s, because the hash
  takes the package whole. With the hash taken over what each
  mutant's file imports and no more, that goes too. The reader is the
  other half: a change to `Read.lean` reads every ordinary function
  again, the 380 s of the five examples above, and nothing short of
  keeping what was read (the kernel as a file, checked against the
  function once) avoids it.

## Defects open, 2026-12-09

A source is not written for gas, and order that changes gas is a
defect. Open ones:

- **`examples/sphincs` is shaped for gas.** `chainIn` is a `choose`
  of four cases where the scheme has a loop of at most three steps;
  `forsTree` writes `forsLevel` nine times where the scheme has a
  loop; `chainBlock` makes four chains a function. Closed when a
  source with the loops, and no `chainBlock`, costs no more than this
  one: the condition on which transformations a and b of `layout.md`
  ("Against code assembled by hand") go in. The plain source is held
  out and measured beside this one (`../archive/stark-verifier.md`).
- **A kernel's requirement is tested where its nodes are written**
  (2026-12-10, `control-flow.md`: step b-1, "Found", and b-2). The
  requirements are tested in the order they are asked, each after
  the node that makes it, and one whose nodes are written after a
  choice is not moved into its side: `rpow`'s turn written with its
  first requirement's nodes after the choice on the bit was 3,742
  for 3,554, and 183 a turn for 163. Closed for a turn of a loop:
  the copy that is lowered puts what each requirement of a body
  needs first (`FGraph::ordered`), and the two texts are one code.
  Open for a kernel's own requirements and a function's, where that
  order would change artifacts: to be measured on them, and taken
  where none is dearer.
- **A test's polarity changes the code.** The first user's `pow` is
  6,493 B written around its branch and 6,505 B as first written: the
  same function with one test stated the other way. The optimizer
  does not put a test into one form before it compares.
- **A hash that takes the ends of loops is given memory of its own
  without the cost model being asked** (`apart_hashes`, 2026-12-09).
  Wherever a hash of parts takes the ends of two loops or more in a
  kernel that does not branch, its parts are stored as they are made:
  no layout with the ends kept on the stack is built beside it and
  the cheaper kept, as every other choice here is made. It gained
  where it was measured (`leaf4-walk` 780 to 774; the plain `sphincs`
  is not laid out without it), and nothing shows it cannot lose: two
  ends that would have stayed in reach pay a store each and the
  memory. Closed when both are laid out and compared, or when the
  rule is taken only where the other layout fails. The same shape
  with no loop, ends of branches, gets nothing (`layout.md`, row 1 by
  hand: the chains written out are not laid out).
- **Forms are not priced at the same count** (2026-12-09). A form's
  price is the model's gas on the costlier path with each loop at one
  turn (`Structured::gas_at`). A function by cases of its count
  (`upto`) has no loop, so it is priced at its dearest case; the same
  function as a loop is priced at one turn; a loop in a function is
  counted once however many calls reach it; and `--turns` changed
  neither figure for the plain `sphincs` (102,968 called and 100,437
  with `chain` written out, at one turn and at two). So the model has
  `upto` at 111,416 and `chain` written out at 100,437 and keeps the
  second, where a known answer runs 88,565 and 100,428. The held-out
  Makefile therefore names the form; that is a choice a person makes,
  which the forms were to take away. Closed when a loop whose count
  has a bound is priced at the bound, as the cases are, and a loop in
  a function at each call that reaches it. Not estimated in lines:
  `gas_at` is read by nothing but the choice of a form, so no code
  changes, only which is kept where forms are compared.

Held-out functions that have a Makefile are checked by `make heldout`,
which runs `check` in each `.context/heldout/*/` that has one and
names none; it is not part of `make check`.

### The case of memory put aside over a loop, 2026-12-09

`Gen tamper-aside` writes, for the first loop of a plan that memory is
put aside over, the state after it that still remembers what was
stored before where the loop may write: `asideOk` is true of the
honest state and false of that one, and where a word was stored
inside the region the file shows it found in the one and not in the
other. `tests/hash` runs it on `leaf4-called`
(`Leaf4CalledAsideTamper.lean`). The rule's two theorems are each
taken there: `aside_in` by `leaf4-called`, `aside_to` by `leaf4-walk`.

## Directories checked and laid out at once, 2026-12-10

The root Makefile runs each directory's `check` and each directory's
lines of `rerun` as a target of its own (`check@<dir>`, `rerun@<dir>`)
under a make of `CHECK_JOBS` (2) or `RERUN_JOBS` (4) jobs, each into
its log; a directory's own make has one job, so what its `check`
lists still runs in the order written. A directory whose Lake package
requires another's by a path waits for it (`tests/do` for
`tests/control`, `examples/imt` for `examples/poseidon`).
`LEAN_NUM_THREADS` is 3 unless given.

Measured (the watch script: seconds, the largest process, the largest
sum of the group):

| | | |
|---|---|---|
| `make rerun DIRS="tests/hash examples/math examples/calldata examples/merkle examples/exp64"` | 328 s, 1,181 MB, 1,811 MB | at most four of `adder lean` at once (counted each second), every artifact byte for byte |
| the same four of them with `examples/exp64`'s graph taken away | 324 s, exit 2 | "failed in examples/exp64" with the end of its log; the three started finish first |
| `make rules`, nothing to rebuild | 39 s, 1,193 MB, 1,258 MB | two directories at a time, `tests/do` after `tests/control` |
| `make -j2 check@tests/meaning check@tests/hash MAKE=false` | exit 2 | each named as failed with its log |

Whole, measured the same day after the reader's step a
(`control-flow.md`): `make check` from nothing, Lean's build outputs
removed, 870 s, 3,002 MB, 7,661 MB (1,429 s, 3,000 MB, 5,201 MB one
directory at a time); nothing to rebuild, 103 s, 1,187 MB, 1,252 MB;
`make rules` after a change to the library, 231 s, 2,337 MB, 8,373 MB;
`make rerun`, 657 s, 2,206 MB, 3,796 MB (2,491 s one at a time). The
12 GB of the group is held by the watch script, not by the Makefile.
cargo waits on its own lock where two directories ask for the build
at once ("Blocking waiting for file lock"), and nothing else does.
