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
| a call whose return address is no JUMPDEST (`return`) | `landIn`, `landThen`, `landWays`, `tower`, `twoHashes`, `twoPicks`, `twoWaysPlain`, `pickPair` |
| a call with an argument in the slot of another (`argument`) | `landIn`, `landThen`, `tower`, `twoPicks`, `pickPair` |
| a call whose result is said to be another node (`result`) | `landIn`, `landThen`, `landWays`, `tower`, `twoHashes`, `twoPicks`, `twoWaysPlain`, `pickPair` |
| a state after a call that says the results lie 16 bytes from where they were written (`place`) | `landIn`, `landThen`, `landWays` |
| a call that gives an address below the bound the function asks (`bounds`) | `landIn`, `landThen`, `landWays` |
| a function that jumps back to its result and not to its return address (`back`) | `landIn`, `tower`, `twoHashes`, `pickPair` |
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

## Five functions held out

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

### What to fix, from the five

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
| 7 | a loop that runs while a word is not zero | `rpow` | none | the language |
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
