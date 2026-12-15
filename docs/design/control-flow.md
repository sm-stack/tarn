# The checker's control flow

What joins the checker's segments: branches, requirements, a contract's
dispatch, loops, and that a call ends one way. The rule for a call is in
`calls.md` and the one for a jump by a table in `layout.md`.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## Segments and the rules that join them

- Control flow in the checker: segments between checker states, joined by
  proved rules, each stated as "what holds from the later state holds from
  the earlier one". `seg_sound` is one segment after another, which covers
  loops that run a fixed number of times. `forkVal_sound` is a JUMPI on a
  node's value; two branches join by ending in the same state and sharing
  what follows, and `choose_sound` reads the arm a branch computed as the
  `ite` node. `ways_sound` is a JUMP to one of several places by a node's
  value, each a branch of its own. `loop_sound` is a loop whose number of
  turns is an input: the body is checked once and the rule holds for every
  count by induction;
  `entry_transfer` and `exit_transfer` change between the kernel's nodes and
  the body's.

## Requirements

- A kernel is total: every node has a value. `require` lists nodes that must
  be nonzero, each with the data to revert with, and `outcomeOf` says the
  call reverts with the data of the first that is zero and returns the
  outputs if none is. So requirements are tested in their order; where in
  the code is the optimizer's choice. The checker follows the JUMPI on a
  requirement like any branch: the failing side must reach a REVERT with
  that data, on a path where the earlier ones hold (`revert_sound`,
  `FailsAt`), and the last piece needs the fact from every requirement
  (`last_held`).

## A contract of several functions

- A contract of several functions is a list of kernels with selectors.
  `dispatch` is its meaning: the function the call's selector names, or a
  revert. The dispatcher is checked like any code against a node list of
  its own (`Gen.dispatchNodes`), and each function as a kernel from its
  entry, where the stack is empty (`empty_transfer`). In the graph text an
  `X <selector>` line starts each function.

## A table read in a loop

- A loop body reads a table of constants with `pick`: the entry at the turns
  left, within a mask. The mask makes the node total and the read safe with
  no bound on the count. The table is data after the code, copied into
  memory before the loop; the checker follows AND, SHL, ADD and MLOAD on
  the counter (`cslot`) and compares memory with the whole table. Memory
  that holds only literals passes through the loop rules (`memOk_lits`).

## What is laid out and proved automatically

- `ite` and `loop` are compiled and proved automatically: the optimizer lays
  out the branch or the loop and writes a plan of its pieces, and `Gen`
  follows the plan with the checker to write every state and the proof that
  joins them (`tests/control`).

## One outcome for a call

- A call of the model ends one way (`Runs.unique`, with `exec_more`, in
  `Sound.lean`), so two bytecode theorems about the same bytes are about
  one outcome. `Straight/Agree.lean` of `tests/straight` uses that for
  `sixteenBuild_is_sixteen`: the two sources of sixteen rounds, with
  `Build` and as a function, are one function. It builds only
  while the two bytecodes are the same bytes, as they are while the two
  sources compute in the same order. Kernels read as the very nodes of
  a `Build` kernel (`mulDivPlain`, `roundsPlain`) are compared by `cmp`
  alone. Of `rounds`, the `Build` kernel `roundsPlain` is compared with,
  no artifact is kept: `tests/control`'s check lays it out again each
  time.

## A loop's count

- A loop's count is a node (`loop b count init j`: as many turns as node
  `count`'s value), not a calldata offset: an array's length is read at an
  offset that is computed. The lower check enters a loop with the counter
  exactly that node, and the upper rule for a loop's result names a fact
  about the count first. The optimizer loads a count that is a calldata
  word where the loop starts, as before; one that is computed it moves
  there (`enter`, scheduled so that no dead copy stays under the state).

## A loop that ends early: two shapes, evaluated and not built

Evaluated on 2026-12-08. Nothing was changed; no probe was built. The
definitions below are proposals and no Lean was run on them.

What meets it:

| | Shape | As it is written today | What that costs |
|---|---|---|---|
| A's Merkle path (`testing.md`), a level the library reverts at | i | the error of the first such level is a word of the state, required after the loop | every level is hashed first: 197,002 for 145,244, 196,977 for 153,233, 198,934 for 103,654 (measured, with the hint: 1.29 to 1.92 times the library) |
| `rpow`, a product that overflows | i | the same, and not gone on with | not built |
| `rpow`, while what is left of `y` is not zero | ii | a count, computed in nine lines | not built |
| E, `invMod` until a remainder is zero | ii | not written | |
| G, Newton's iteration until two turns agree, within 255 | ii | not written; that none agreed is a requirement after the loop, which exists | |
| the leanSPHINCS verifier, a refused signature | neither alone | every layer is computed and the flags are joined at the end | 77,006 to 83,257 where the verifier takes 38,047 to 74,458 (`layout.md`) |

The verifier's case is a third thing: it answers 0 at the first
encoding that is no codeword, which is a return and not a revert, from
a function a loop's body calls. It needs shape i with an outcome that
returns, and a requirement in a function (`calls.md`), besides.
`rpow` and E also choose in the body by a bit, which is its own wall
(`testing.md`). So of the six, shape i alone opens A's three paths and
shape ii alone opens G.

### i. A body that requires

- The meaning, in `Lang.lean`. Values stay total: `turns` is as it is,
  and a `loop` node has a value whether or not a turn's requirement
  held. Only the outcome learns of the loop.

      structure Body where
        nodes : List Node
        next : List Nat
        requires : List (Nat × List Nat) := []

      /-- The data of the first of `reqs` whose node is zero. -/
      def firstFail (v : Nat → Nat) : List (Nat × List Nat) → Option (List Nat)
        | [] => none
        | (r, data) :: reqs => if v r = 0 then some data else firstFail v reqs

      /-- The same over `r` turns from `σ`: of the first turn that has one. -/
      def turnsFail … (reqs : List (Nat × List Nat)) (size : Nat) : Nat → List Nat → Option (List Nat)
        | 0, _ => none
        | r + 1, σ =>
          match firstFail (den μ cd inner (loopEnv size σ (r + 1)) body) reqs with
          | some data => some data
          | none => turnsFail … r (turn μ cd inner body next size (r + 1) σ)

      inductive Req where
        | node (r : Nat) (data : List Nat)
        | turns (b count : Nat) (init : List Nat)

  `Loops` gets a third field, `failed`, which `loopsBelow` defines by
  `turnsFail` as it defines `turned` by `turns`, and `outcomeOf` a
  third case: at `.turns b count init` the call reverts with what
  `L.failed b` gives of the count's and the state's values, and goes on
  if it gives nothing.
- The order of requirements stays a list, and that is the whole of it:
  a `.turns` item stands where the loop stands among the kernel's
  requirements. Those before it are asked before the loop, then each
  turn's in the body's order, turn by turn, then those after. A body's
  requirements with no item naming the loop are not asked; `Build` and
  the reader write the item with the loop.
- What is read more. For a kernel written with `Build`, about 30 lines
  of `Lang.lean`: `firstFail` 5, `turnsFail` 9, `Req` 4, the field of
  `Loops` with its two places 10, `outcomeOf` 3 (counted from `turn`,
  `turns`, `loopsBelow` and `outcomeOf` as they stand: 3, 4, 16 and 4
  lines). For a function read from an ordinary one nothing of that is
  read, and `Plain.lean` gets 6 lines:

      /-- `iterate` with a step that may revert: a step is given what
          follows it, as a helper that requires is. -/
      def iterateAsk {σ : Type} : Nat → σ → (Nat → σ → (σ → Outcome) → Outcome) → (σ → Outcome) → Outcome
        | 0, s, _, rest => rest s
        | n + 1, s, step, rest => step (n + 1) s fun s => iterateAsk n s step rest

  A's level is then the library's: two `.requireElse` and the next
  state given to `rest`, no `err`.
- The checker. No rule of `Check.lean` is expected: a failing side in
  a turn is a `forkValOk` and a `revertOk`, as the kernel's is.
  `loop_sound` and `loop_to` (`Loop.lean`) take a second continuation,
  that the outcome is the revert wherever `turnsFail r σ` gives data,
  and the first only where it gives none; the induction is the one
  there, with `turnsFail` unfolded a turn at a time. 60 to 90 lines,
  counted from the two rules (22 and 23) and `FailsAt`'s three lemmas
  (25). `Sound.lean`: `FailsAt`, `Held`, `outcomeOf_failsAt` and
  `last_held` over `Req`, 30 to 40. `Call.lean`, where `Loops` are
  built and compared: 20 to 40. `Refine.lean`: a body's requirements
  tied to the source body's, and `turnsFail` of one the other's as
  `turns_rel` does for `turns`: 60 to 100, from the 72 lines of its
  section on a loop.
- `Gen.lean` follows a requirement in a turn where it now throws ("a
  requirement inside a function or a turn of a loop"), 40 to 60. The
  optimizer carries a body's requirements (`lower.rs`), lays a test
  in a turn (`Asking`, which places the kernel's) and prices a revert
  from a turn: 100 to 160.
- The reader: `Prog.loop` with a step that asks, and the companion of
  `turns_ok`, that `iterateAsk` is `rest` of `iterate` where no turn
  fails and the revert of the first that does. 120 to 180 lines of
  `Expr.lean`, counted from the loop's case of `Prog.comp_ok` (about
  140) and `turns_ok` (16); 50 to 70 of `Read.lean` from its `loop`
  (90); 60 of cases in `ReadTest.lean`.
- In all 480 to 740 lines that are not trusted, 30 that are for a
  `Build` kernel and 6 for a function.
- What it would give A, estimated from the turn's price (12,161 with
  the hint): a path that fails at level k costs about k turns, where
  the library costs k of its own, so the three rows that lose would
  stand near the 0.62 of the rows that win. Not known: the accepted
  path. A level loses `err`, a word of the state, with the seven
  operations that make `here` and keep `err` (25 gas and their moves),
  and gains two tests, a PUSH2 and a JUMPI each, 26: by count about
  even on 12,161, and not measured.

### i, with no trusted file: the flag stays in the state

Asked: with `err` in the state as today, is code that leaves the loop
once `err` is set provable? Yes, under two conditions the checker
would have to decide by the shape of nodes.

- The flag keeps a value that is not zero. A's is
  `wadd err (wmul (wiszero err) here)`: a check of that shape, or of
  `ite (var e) (var e) x`, and a lemma by induction that a flag not
  zero at one turn is the same word after any number more.
- Each requirement on the flag after the loop reads the flag alone,
  and is the next in the kernel's order after those known to hold
  where the loop starts. Then the test in a turn is the same
  operations over the turn's value of the flag as the requirement's
  over the loop's component (a walk of the two cones), so the
  requirement's node is zero, those before it hold on this path, and
  `FailsAt` gives the revert as the kernel's outcome.

  The rule's induction is `loop_to`'s with that fact carried. Nothing
  of `Lang.lean`, `Plain.lean` or `Evm.lean`: the kernel means what it
  means today, every turn computed.
- What it takes: the check of the flag and its lemma, 40 to 60 lines;
  the two cones and that they agree, 80 to 120; the rule, 50 to 80;
  `Gen.lean` 30 to 60; the optimizer, which has to find the flag and
  its requirements and lay their tests in the turn, 100 to 160. 300 to
  480, counted from `stepOk` with `slotStep_sound` (74 lines) for a
  check of slots by shape and from the two loop rules.
- Why it is not the smaller way it looks. The source keeps the flag,
  so a requirement still cannot be written where the library has it.
  Which source gets the exit depends on how one line is written: a
  flag kept by `wor` is not kept by value, and the rule would pass it
  by, which is a source's shape deciding gas. The checks are rules
  with one user that is built (A; `rpow` is not). And the accepted
  path pays the test on top of the arithmetic that keeps the flag, 16
  gas a level and nothing saved, unless a further rule lets the head
  hold the flag as the literal 0: dearer on the path that returns,
  which a change for gas may not be.
- Between the two: `iterateAsk` in `Plain.lean` (6 trusted lines), read
  into today's kernel as the flag and its requirements in the one
  shape the rule knows. `Lang.lean` is untouched and the source says
  what the library says, for the reader's lowering (150 to 230 lines)
  on top of the 300 to 480. A kernel written with `Build` gains
  nothing.

### ii. The remaining turns skipped

- The meaning, in `Lang.lean`. A body names a node that stops the
  loop, and `turns` asks it before each turn:

      structure Body where
        …
        stop : Option Nat := none

      def turns … : Nat → List Nat → List Nat
        | 0, σ => σ
        | r + 1, σ =>
          if stopped … (loopEnv size σ (r + 1)) then σ
          else turns … r (turn … (r + 1) σ)

  where `stopped` is false for `none` and "the node is not zero" for
  `some s`. The state where it stops is the loop's value: nothing of
  the turns not taken is in it, no flag and no choice. `outcomeOf` and
  the order of requirements are untouched: the loop is still a total
  function of its count and its first state. With shape i, a turn that
  stops asks nothing, and `turnsFail` makes the same test first.
- What is read more: about 8 lines of `Lang.lean`, but in `turns`,
  which every loop's meaning goes through: each proof that unfolds it
  (`loop_sound`, `turns_ok`, `turns_rel`, `Call.lean`) meets the new
  `if` and needs a line that `none` never stops. The other way, a
  second `turnsUntil` and two more kinds of node, leaves `turns` as it
  is and adds a case to every match on `Node` (about 25 places). For a
  function, 5 lines of `Plain.lean`:

      /-- `iterate`, ending before the first step for which `go` is zero. -/
      def iterateWhile {σ : Type} : Nat → σ → (Nat → σ → Nat) → (Nat → σ → σ) → σ
        | 0, s, _, _ => s
        | n + 1, s, go, step =>
          if go (n + 1) s = 0 then s else iterateWhile n (step (n + 1) s) go step

  `rpow`'s nine lines of a count are then `iterateWhile 256` on what
  is left of `y`, and G's loop `iterateWhile 255` on whether two turns
  differ by more than 1.
- The checker. The head forks twice, on the counter (`forkOk`) and on
  the stop node (`forkValOk`), both to the exit. The exit's state has
  the counter as the literal 0 today (`cfork`'s `toZero`), so the side
  that stops drops its counter first. `loop_sound` and `loop_to` take
  the case in the same induction, 40 to 70 lines from their 22 and 23;
  `exit_transfer` as it is. No rule of `Check.lean` expected.
  `Refine.lean`: the lowered body's stop node is zero where the
  source's is, in `turn_rel` and `turns_rel`, 40 to 70.
- `Gen.lean` 30 to 50. The optimizer: the head with a second test,
  and a loop whose turns are not its count, which the cost check
  (`turn` lines of `.gas`) has to count as they are run: 60 to 100.
- The reader: `turns_ok` with a step that may stop (20 to 30),
  `Prog.loop` in its six places (30 to 50), `Read.lean` (30 to 40),
  `ReadTest.lean` (40).
- In all 270 to 450 lines that are not trusted, 8 that are for a
  `Build` kernel and 5 for a function.
- With no trusted file: a word of the state that says done, and every
  component, that word among them, `ite (var d) (var j) x`. A check
  of that shape and a lemma that a state with the word set is every
  later state; the head tests the word and leaves, and on the side
  that goes on each choice is read as its arm by `chooseOk`, which
  exists, so the body is laid out with no branch. 150 to 250 lines and
  80 to 130 in the optimizer. Provable, and heavier on the source than
  the flag of shape i: a `choose` for each component in every body,
  and the condition a turn late, since it must be in the state.

### What the counts are of, and the order

Every count above is of the definitions and lemmas named with it, as
they stand, plus the cases a new form adds to each match. The last
estimate made this way (a choice at the end, `reader.md`) was half of
what was written, 374 lines for about 190. Doubled, shape i is 1,000
to 1,500 lines and shape ii 550 to 900. No count is of a probe.

| Way | Trusted, `Build` | Trusted, a function | Not trusted, counted | The source |
|---|---|---|---|---|
| i, a body that requires | 30 | 6 | 480 to 740 | the library's shape |
| i, the flag and a rule by shape | 0 | 0 | 300 to 480 | the flag, in the one shape |
| i, `iterateAsk` read as the flag | 0 | 6 | 450 to 710 | the library's shape |
| ii, a node that stops | 8 | 5 | 270 to 450 | the library's shape |
| ii, a word that says done | 0 | 0 | 230 to 380 | a choice for each component |

Were one built: shape i as a body that requires, first. It has the one
user that is built and measured, its meaning leaves every value total
and the order of requirements a list, and for a function the 6 lines
are all that is read. The ways with no trusted file spend more lines on
rules by shape than the trusted ones they save, and leave gas to how a
line is written. Shape ii has no user that it alone opens but G, which
is not written.

Decided on 2026-12-08: neither shape is built. What shape i alone opens
is A's three paths that revert, and it changes `Lang.lean`; shape ii
alone opens nothing that is written. The design stays here as it is,
and is looked at again when a second function needs it, with the
memory a kernel writes (`memory.md`), which waits on the same.

## A loop the code leaves: built, 2026-12-09

Stage 1c-3 of `../archive/stark-verifier.md`. The two shapes above were proposals
for the kernel language; this is neither. The kernel's loop takes every
turn and keeps a word that says done (`reader.md`: `fore`), so its
meaning is what it was, and the trusted files and `Check.lean` do not
change. Two rules were added, one to each layer.

**STOP, the lower check (`Loop.lean`).** A turn begins by testing the
word; where it is not zero the code jumps past the loop.

- `frozenOk c next vf f size`: `vf` is component `f` of the state, and
  where it is not zero the turn the kernel writes leaves every
  component as it was (`keptAt`: the next of component `j` is `wvar j`,
  or an `ite` on `vf` whose first arm is `wvar j`).
- `stopOk c size s`: the state at the exit names only literals,
  calldata words and components of the loop's state, and its memory
  only literal words.
- `loop_stops`: as `loop_to`, with those two and a body that has a
  third way out, to the exit, where `vf` is not zero. By `frozen_turns`
  every turn left leaves the state, so the exit's state is `wturns` of
  the whole count. The turn itself is joined from rules there were:
  `forkVal_to` at the test, `seg_to` for the six steps of the stub,
  `choose_sound` where the turn goes on (each component is then the
  arm of its `ite` for a zero word).
- A body that fails has no rule of its own: the failure is the same
  word, and the requirement after the loop is `forkValOk` and
  `revertOk` as for any other.
- The plan's line: `STOP <vf> <steps to the JUMPI> <steps of the
  stub>`, the first line of a turn. `Gen` checks `stopf` (`forkValOk`),
  `stops` (`segOk` from the taken side to the exit's state, exactly),
  `frozen`, `stopped` and `chose` (`chooseOk`).

**MASK, the upper check (`Refine.lean`).** `maskOk`: an `add x (mul
(sub y x) (iszero c))` of the kernel of words stands for the source's
`ite c x y`, its three premises the facts of `c`, `x` and `y` as exact
words. `mask_sound` by `sel_word`. `factAt` tries it after `ruleOk` and
`convOk`. A choice between residues is still refused.

**The code (`lower.rs`, `structured.rs`).** A word `ite` in a turn that
is neither the pair of a hash put in order nor a component's own
`ite (var 0) ..` is lowered to the mask, one ISZERO for each test
(`zeros`). The loop: after the LOOP cut a stub `JUMPDEST PUSH0
SWAPn POP PUSH2 done JUMP` (the counter made 0, so the exit's state is
the one the test's JUMPI leaves); at the body's start `DUPn PUSH2 stub
JUMPI`; `done` is a JUMPDEST after the loop's JUMPI. A turn is 16 gas
more and the exit 1; a call that leaves is 36 from the test to `done`,
written `side <JUMPI> <2 turns - 36> 0` for the cost check. A loop on
one side of a branch is moved before it (`settled`). The entry of a
loop that stops is searched as deep as a call's arguments
(`deep_entry`): a done word of zero above three more zeros was past
five moves. A word hashed in the turn is not stored before a loop that
stops (`stopOk` keeps no word of the state in memory), and a store at
offset 0 before a loop is priced as PUSH0 (it was 6 for 5, found by
`evmrun cost` on the draw).

**Not followed, refused by `Gen` with the reason:** a loop that stops
in a function that writes at an address; a mask between residues.

**Tamper (`Gen`, `stopCases` and the fact's kind `isMask`), each
refused in `tests/do` for `sumUntil`, `firstOver` and `mixUntil`:** a
turn that changes the state said to keep it (`frozenOk`); another
component said to be the done word (`frozenOk`); the test said to be of
another component (`forkValOk`); an exit that names what a turn
computes (`stopOk`); a mask with its arms exchanged (`maskOk`).

**The users.** STOP and MASK: the three kernels of `tests/do`, and
held out `rpow`, the draw and `_verify`. Gas, execution alone, by
`evmrun diff` (means over 5,000 calls) and `evmrun gas` (one call):

| | Path | Baseline | Here | |
|---|---|---|---|---|
| `sumUntil` (168 B for 205) | mean | 617 | 725 | 1.175, loses |
| `firstOver` (124 B for 183) | mean | 696 | 700 | 1.006, loses |
| `mixUntil` (148 B for 273) | mean | 1,310 | 1,092 | 0.834 |
| `rpow` (309 B for Solady's 208 in a wrapper) | `y` 0 or 1 | 286 | 688 | 2.41, loses |
| | `y` 2 or 3 | 514 | 1,161 | 2.26, loses |
| | `y` 255 | 1,882 | 3,999 | 2.12, loses |
| | `y` 256 | 1,431 | 4,472 | 3.13, loses |
| | `y` 65535 | 3,706 | 7,783 | 2.10, loses |
| | `y` 65536 | 2,479 | 8,256 | 3.33, loses |
| | `x` 0, `y` 65535 | 201 | 7,807 | 38.8, loses |
| | overflow at the first square | 327 | 678 | 2.07, loses |
| | mean | 3,274 | 12,673 | 3.87, loses |
| | a turn | 131 or 228 | 473 | |
| the draw (420 B for 389) | one hash | 785 | 847 | 1.079, loses |
| | two hashes | 1,130 | 1,542 | 1.365, loses |
| | a turn | 345 | 695 | |
| `_verify`, the library's shape | a level | 19,405 to 19,501 | 24,072 | 1.24, loses |
| | depth 1 | 66,855 | 24,325 | 0.364 |
| | depth 8 | 202,928 | 192,829 | 0.950 |
| | depth 16 | 358,360 | 385,405 | 1.075, loses |
| | depth 32 | 669,086 | 770,557 | 1.152, loses |
| | an index not 0 or 1 | 198,454 | 211,511 | 1.066, loses |
| | a sibling not below the modulus | 189,523 | 200,834 | 1.060, loses |
| | both | 143,221 | 143,615 | 1.003, loses |
| | mean | 195,246 | 190,735 | 0.977 |

`rpow`'s `x` and base are 1.000000001e18 and 1e18. The library's
`_verify` pays 25,096 before its first line for the two words it reads
from storage (`examples/imt`: `Entry`), which is why the whole call
wins where the level loses. `examples/imt` as it is: a level 12,139,
the mean 119,565, and the three rows 192,701, 192,677 and 192,687.

Why each loses, measured (`evmrun split`, `rpow` at `y` 65535:
computing 3,161 for Solady's 964, copies 2,384 for 920, SWAP and POP
1,709 for 569, branches 529 for 1,253):

- A turn computes every side. `rpow`'s turn squares, rounds, tests
  both overflows and multiplies into `z` whatever the bit is, and
  chooses by about ten masks: the done word over each of six
  components, the two requirements under their tests, the inner `if`.
  Solady's turn is 131 where the bit is 0.
- `x` 0 does not skip the loop: a loop on one side of an `if` is laid
  out before it and runs whichever side is taken.
- `_verify`'s `if index == 0` has a call on each side, and both are
  made: two hashes a level. The level that fails is now the last one
  hashed (the row of both errors is the library's within 400), where
  `examples/imt` hashes every level.
- The draw computes the eight reductions and the two words on a hash
  it refuses as well.

A jump for an `if` that does work is stage 4. Three smaller things
that would not wait for it, none done: a choice pushed into the
arguments where the two sides call one function (a pass over `Dp`
with a lemma that a body reads only the variables it names, which
`Do.lean` does not have); a `break` as an event of the turn and not a
join (a mask less for each component); `ite c 1 0` as two ISZERO.

**Measured.** `Loop.lean` alone 2.2 s, 505 MB; the library 15 s
(1,225 MB in one process, 1,303 MB together); `tests/do` regenerated
128 s (1,517 MB, 1,521 MB) and its check 33 s (1,414 MB, 4,170 MB);
the held-out artifacts 1.7 s and 1,758 MB (`rpow`), 2.1 s and 1,865 MB
(the draw), 80 s and 2,994 MB (`_verify`). Lines: `Loop.lean` 182,
`Refine.lean` 89, `Gen.lean` 181, `lower.rs` 70, `structured.rs` 80,
`words.rs` 9.

## Control flow in a turn: probed and designed, 2026-12-09

Stage 2 of `../archive/stark-verifier.md`'s order. Nothing of this section was
built when it was written; what was is recorded after it.

### Three probes

A1. **A turn with a JUMPI and a join, by hand.** Two codes written in
instructions with their kernels of words, facts and plans, given to
`Gen` as it is: `countOver` (a counted loop whose turn adds where a
word is over a bound; `loop_to`) and `firstOver` of `tests/do`
(`loop_stops`). Both are accepted with no change to `Check.lean`,
`Loop.lean` or `Gen`: a turn is already a plan of its own, and a
`FORK` with its `JOIN` in a turn is followed as anywhere.

| | Mask (built) | Jump (by hand) | solc |
|---|---|---|---|
| `countOver`, mean of 5,000 | 579 | 510 (93 B; proof 1.1 s, 1,487 MB) | |
| `firstOver`, mean of 5,000 | 700 | 512 (114 B; 1.4 s, 1,527 MB) | 696 |

By `evmrun diff`; both theorems' axioms pinned. Scratch, not kept.

A2. **Where the done word lives.** Two routes. Either the word stays
in the kernel's state and leaves the stack (the code never begins a
turn with it set, so it is the literal 0 at the head), or the kernel
language's own `fail` (`Kernel.lean`: `Step.fail`, `Body.requires`)
carries a failure through both layers. The first needs one lemma,
`done_at`: at every head the code reaches the word is 0, from
`frozen_turns`; proved in scratch in 2.0 s. The second was estimated
at three times the lines. **Decided: the first.** The second waits
for an error that carries arguments. Limits of the first: a revert's
bytes are fixed in the kernel; a function that fails called from a
turn is not in this stage.

A3. **A loop on one side of a branch.** Two lines of the optimizer
keep it out: `settled` moves the loop before the branch, and
`steps_of` refuses "a loop inside a branch". With both off in a
scratch copy, held-out `rpow` is 292 B for 309, proved (2.9 s,
1,786 MB), agrees on 5,000 inputs and with the cost model; `x` 0 is
75 gas for 7,807 and the mean 8,379 for 12,673. Not checked then:
that every existing artifact is the same bytes without the two lines.

### The design

Three things, built in this order, a commit each.

1. **An `if` in a turn as a jump.** No new rule (A1). The optimizer
   lays a turn's word `ite` out as it does one outside a loop, sides
   and a join, and keeps the mask where the cost model says so (below,
   c).
2. **A loop on a side stays on its side.** The two lines of A3.
3. **A way out of the middle of a turn, and a REVERT in place.** New
   rules, in `Loop.lean`, none in `Check.lean`:
   - `under K n`: what node `n` is known to be below the forks passed,
     `K` a list of facts. The answer to b, below.
   - `leaveOk`: at a state in the turn, with `K`, the next of the done
     component is not zero under `K`, and the exit's state is the
     state there with the next of each component read under `K`.
   - `loop_leaves`: a loop whose turn has such ways out. By
     `frozen_turns` the turns left keep the state, so the exit holds
     `wturns` of the whole count. With every way out a leave, the done
     word is 0 at each head (`done_at`) and no place of the stack holds
     it.
   - `failOk` / `heldOk`: a leave whose done word is a literal of 2 or
     more ends in a REVERT there, with the bytes the requirement after
     the loop names for that literal: `FailsAt` at the point, `Held`
     for the requirements before it.

   Mutants each must refuse: a leave where the done word is 0 under
   the facts (`leaveOk`); an exit that names the state before the turn
   where the turn had changed it (`leaveOk`); a fact said of the other
   side of its fork (`under`); a REVERT with another error's bytes
   (`failOk`). Users, unrelated: `tests/do` (`firstOver`, `sumUntil`,
   `mixUntil`) and held out the draw, `rpow`, `_verify`.

Estimated lines, with stage 1c's ratio of written to estimated (1.8):
2,500 to 4,300. A function that fails, called from a turn, would add
550 to 900 and is the stage after.

Estimated gas, counted by hand before building (the measured column is
added when built): `rpow` a turn 160 to 175 where the bit is 0 and 265
to 290 where it is 1, **losing** to Solady's 131 and 228 (the count
this loop has and Solady's does not: out of this stage, and the row
stays); the draw's turn 650 to 680 for 785; `_verify` a level 12,120
to 12,180 for 19,405 to 19,501.

### a. Does `loop_leaves` hold `loop_stops`?

Yes. STOP is a leave at the first step of a turn whose one fact is
that the done word is not zero: `keptAt` says exactly that the next of
each component under that fact is the component, which is what
`leaveOk` asks. So `loop_stops` becomes a case of `loop_leaves`
proved from it, the plan's `STOP` a leave at step 0, and the loop
rules stay two (`loop_to`, `loop_leaves`) instead of three. Tamper
cases: STOP's four (two of `frozenOk`, the test's component, the
exit's names) stay, since a loop that keeps its word on the stack (a
mask kept by the cost model) still takes them, and the four above are
added: four to eight, over two rules and not three. If the proof of
the case is longer than `loop_stops` itself (182 lines), both stay as
written and this paragraph is corrected.

### b. `under` is of facts, and where a kind is added

`K : List Known`, and `Known` an inductive with today two kinds: `nz
n` (node `n` is not zero) and `zero n`. `Known.holds` says what one
means of a machine; `under` reads a node through `K`: an `ite` whose
test `K` settles is its arm, `iszero` of a settled node a literal,
anything else itself. A fork gives its fact by `forkVal_to` as now.
Stage 3's fact, `x + c ≤ y`, is a third constructor `le x c y`, and is
added in three places, all in the one file: the constructor with its
case of `holds`; `Known.of`, which reads a fork's node (`lt`, `gt` and
their `iszero`) into the fact it gives; and the reader of an access
that asks for it. `under`'s soundness is by cases on `holds` and does
not change for a kind `under` does not read. `chooseOk` of
`Check.lean` stays as it is, one fact at a join; `under` is used only
where a turn leaves.

### c. Counting the ways through a turn

A turn with `k` choices has up to `2^k` ways, and `no_way_dearer` gave
up on `exp64` for that. Here no way is listed:

- The model's cost of a turn is kept as a tree: a choice is a node
  with its two sides, what is between choices a number. The dearest
  way and the cheapest are one walk of the tree (the sum of each
  node's larger side, or smaller), linear in `k`.
- A turn is built twice, every choice a mask and every choice a jump.
  The jump form is kept if its dearest way is no dearer than the mask
  form's one way, and its cheapest is cheaper. That is "no way dearer"
  exactly, since the mask form has one way.
- Up to `k = 4`, each choice is then tried back as a mask alone, in
  the source's order, and a mask kept where the dearest way falls:
  `k + 2` builds at most, six.
- Past four, only the two forms are compared. Where the jump form's
  dearest way is dearer, the mask form is kept: the turn's gas does
  not depend on the data, and no call pays more than before.

### Counted in the held-out verifier's source

Of the 63 `for` of `WideFib/*.lean`, nine are a `while` written as a
`for` with a `break` or `return` first in the turn, their count a
bound and not the number of turns: `Domain.lean:33`, `Channel.lean:53`,
`Fold.lean:196`, `Merkle.lean:39`, `Fri.lean:40` and `:45`,
`Pcs.lean:67`, `:71` and `:79`. A loop with no count is out of this
stage, and `rpow`'s row loses for it.

## Control flow in a turn: built, 2026-12-09

The three of the design, a commit each. `Lang.lean`, `Plain.lean`,
`Evm.lean` and `Check.lean` are as they were.

**1. A choice in a turn as a branch.** No rule of the checker is new.
The turn is lowered twice, every choice a mask and every choice left a
choice (`lower.rs`), and the second is laid out as a code of its own by
the branch machinery and taken into the loop (`structured.rs`:
`Piece`). Kept by the cost model: cheaper, and the dearest way through
no dearer than the mask's one. Of c above, only the two forms are
compared; a choice tried back as a mask alone, up to four, is not
built. `largest` of `tests/do` is the kernel whose mask is kept (521
for solc's 886): its jump form is not cheaper, or dearer some way
through.

**2. A loop on a side of a branch stays there.** A loop is placed as a
call is, in the innermost region that holds what reads it.

**3. A turn that leaves.** `Loop.lean`, 376 lines:

- `signOf c K fuel x`, `under c K fuel o`: whether node `x` is zero,
  and what node `o` is, on a path that knows `K`, a list of nodes each
  with whether it is zero. An `ite` whose test is settled is its side.
  `Known` says the list holds: a conjunction of `Chosen`, each given by
  `forkVal_to` at the fork the path passed.
- `leaveOk`: from a state in the turn, each component of the exit's
  state is what the turn's next value is under `K`, the next of the
  word that says done is not zero under `K` (`signOf … = some true`),
  and of memory the exit keeps literals. `leave_transfer` carries the
  state to the exit a turn later.
- `goesOk`, `readOk`: where the turn comes back, the word's next is
  zero under `K`, and the state at the end is read under `K`.
- `startsZero`: the word starts as the number 0.
- `loop_leaves`: as `loop_to` from a head where the word is zero. A
  turn comes back with it zero, or is at the exit with it set, and
  `frozenOk` with `frozen_turns` says the turns left keep that state.

The plan says `LEAVES <word>` where `STOP` was, `LEAVE <test> <side>`
at a fork one side of which leaves, the leaving side's plan to `OUT`,
and then the turn's. `Gen` (277 lines) follows them; where the code
tests a node other than the plan's because an earlier test was
settled, it reads the test through `under`. The optimizer (294 lines)
finds the forks one side of which sets the word for sure, lays that
side out to the loop's exit and goes on with the other; a test the
path has settled is no JUMPI. A loop is laid out four ways (leaving or
not, its turn's code together or apart) and the cheapest kept.

Four to six mutants are refused (`leaveCases`, in each `*FactsTamper.lean` of
`tests/do`): a leave without the test's fact, a leave on the path that
goes on, `goesOk` on the path that leaves, an exit that has the word
as found, a word that does not start 0, a turn's end read without the
fact. Users: `sumUntil`, `firstOver`, `mixUntil` and `sumOdd` of
`tests/do` (`sumOdd` added: a leave, a branch that joins, a leave),
and held out the draw of a field element.

**Corrections to the design.**

- a. `loop_stops` is not proved from `loop_leaves`; both stay as
  written. A STOP is not a leave at step 0 as the rule came out:
  `loop_leaves` starts a turn from a word that is zero, and
  `loop_stops` from any. And `loop_stops` now has no artifact
  (`testing.md`): every loop `tests/do` holds leaves. Held-out `rpow`
  falls back to it, since its word is not set by one test on the
  turn's own path ("a turn does not leave on each way that sets the
  word that says done").
- b. `Known` is not an inductive of kinds. It is a list of a node and
  a Boolean, and `x + c ≤ y` would be a fact about a node `lt` or `gt`
  as it is. Whether stage 3 needs more is open.
- The word that says done is still a place of the stack: 0 at every
  head, pushed once. Removing it (A2's "no place of the stack holds
  it") is not built.
- A REVERT in place (`failOk`, `heldOk`) is not built. A `throw` in a
  turn leaves the loop and the requirement after it reverts, as
  before: one JUMPI more on the failing path only.
- Not followed: a leave inside a side that joins (nested ways out),
  and a leave from a turn that calls a function that fails.

**Measured.** `evmrun diff`, the mean of 5,000 calls (`make -C tests/do
check`; the held-out by `make check` in each directory; `countOver` in
scratch), each code at its model's price on every call:

| | Mask (before) | Step 1 | Step 3 | Baseline | Estimated |
|---|---|---|---|---|---|
| `sumUntil` | 725 | 580 | 407 (153 B) | solc 617 | |
| `firstOver` | 700 | 483 | 372 (102 B) | solc 696 | 512 by hand |
| `mixUntil` | | 858 | 738 (130 B) | solc 1,310 | |
| `sumOdd` | | | 528 (172 B) | solc 728 (218 B) | |
| `largest` | 521 | 521, the mask kept | 521 (84 B) | solc 886 | |
| `countOver` | 579 | 526 | 526 (93 B) | | 510 by hand |
| the draw (held out) | 847 | 738 | 676 (398 B) | 785 | a turn 650 to 680 |
| `rpow` (held out) | 12,673 (its loop before the branch) | | 7,447 (377 B), **loses, 2.27 times** | Solady 3,274 | a turn 160 to 175 and 265 to 290 for 131 and 228 |

`rpow` **loses, and by more than estimated**: the estimate was 1.16 to
1.34 times Solady's by the turn's row (160 to 175 for 131, 265 to 290
for 228) and 1.14 to 1.21 times by the row of whole calls in the
table of the stage before (`y` from 255 to 65,536); the call measured
is 2.27 times (7,447 for 3,274). Beside the count Solady's loop has not, which the estimate
had, its error is set inside a side that joins, so no test of the
turn's own path settles the word and the loop keeps the STOP form: a
test at each head, the word on the stack, every choice after the
error still made. A turn of it was not measured by itself.
`countOver` is 16 over the code written by hand.

Lines written: 366 in steps 1 and 2, 989 in step 3 (`Loop.lean` 376,
`Gen` 277, `structured.rs` 294, `tests/do` the rest): 1,355 for an
estimate of 2,500 to 4,300, with the REVERT in place, the word off the
stack and `loop_stops` as a case not built.

**The optimizer's time.** A turn laid out as a code of its own in
every candidate made step 1 slower, and step 3 lays a loop out four
ways. `adder lean`, the binary before step 3 and after, back to back:
`sum-odd` 272 s to 281, `sum-until` 42 to 65, `first-over` 11 to 13.
Against the binary of `948b1fb`, before step 1, measured afterwards
(`layout.md`, "The search's time"): `sum-until` 46 to 54 s then and 64
to 67 now, `first-over` 12.4 and 13.5. The first sentence was wrong
by that: `sum-until` was 46 s before any of the three steps.
No layout of a turn is kept between candidates: open.

**Held-out `_verify`** (the tree of `examples/imt` with a `for` and a
`throw`): built and proved (`make regen` there, 260 s, peak 1,333 MB).
The choice of which hash a level calls is a branch with a call on each
side; the two errors are forks that join, and the loop keeps the STOP
form, since the word is set inside a side that joins. A turn is 12,146
by the model, as estimated (12,120 to 12,180), for the example's
12,139 and the library's 19,405 to 19,501. Over the example's 5,000
paths, 3,041 of them reverting (`evmrun diff` against the library),
the mean is 96,226 for the example's 119,565 and the library's
195,246: a path that fails leaves the loop where the example's code
takes every turn. 13,652 B for 13,606.

**Every other artifact is the same bytes.** `adder lean` again on each
graph of `examples/` and `tests/` but `tests/do`, with each Makefile's
options (1,278 s, peak 1,176 MB): no file under `artifacts/` differs.

**A hash's two words are not a jump.** In `examples/merkle`,
`examples/imt` and `examples/sphincs` the turn that chooses which word
of a hash comes first is lowered the same with choices as branches as
with masks, so the branch form is not tried (`main.rs`: "No turn has a
choice a branch can take"): the choice is of where a word is stored,
an address computed from the bit, and no word is chosen. A level is
what it was: 148 in a FORS tree, 172 and 198 in a layer. c of
`layout.md` ("Against code assembled by hand") is still to build.

**What `make heldout` runs.** The draw, `rpow`, `_verify` and the
plain `sphincs`, each with its comparison in revm; `_verify` against
the library of `examples/imt` on its 5,000 paths since this was
written (it had none). Not the layout of `hash2` by hand
(`Hash2Hand.lean` was built once, by itself), and the plain `sphincs`
has no proof to build.

## The layers a function goes through: a shorter way, designed 2026-12-09

Nothing built. Asked: the reader going down to `Kernel.lean` itself,
with `break` and `throw` as its `Ended`, what stays and what goes;
and how the choice of which function is written out should grow.
Counts are of the files as they stand (`wc -l`, `grep`), and lines to
write are estimates from them.

### Today

A `do` function is read to a `Dp` (`Do.lean`, 2,743 lines), a `Dp`
is a `Prog` (`Dp.whole`; `Expr.lean`, 1,928), a `Prog` writes nodes
of the old language (`Prog.comp`, into `Lang.lean`'s `Node`),
`Bridge.lean`'s `up` (181) carries those to `Kernel.lean`'s (389), and
both checkers are stated there. Five forms for four meanings: `Dp` and
`Prog` are the reader's, `Lang` is what is read of a kernel written
with `Build`, `Kernel` is what the checkers mean.

- **`break` and `throw` are a word of the state.** `fore` lowers to a
  loop with a flag first in its state: 0 while it goes on, 1 after a
  `break`, the error's number and 2 after a `throw`. A turn whose
  flag is set keeps everything, the kernel's loop runs every turn of
  its count, and a requirement on the flag after the loop is each
  `throw`. About 900 to 950 of `Do.lean`'s lines are of that alone
  (`Dp.evt`, `maskOuts`, `Dp.pure`, `posts`, `foreTup`, `scoped`,
  `coded`, `markOk`, and from `loopExc_flag` to `fore_turns`).
- **The code leaves all the same**, by a rule of the lower checker:
  `loop_leaves` (`Loop.lean`, 30 lines on 290 of support) says a turn
  that sets the done word may jump to the exit, because the turns
  left would keep the state. Four artifacts of `tests/do` take it,
  none of `examples/`. `loop_stops` (35 lines on 145) is taken by no
  artifact.
- **`Kernel.lean` has more than anything uses.** `Step.stop` and
  `Step.fail`, `Ended.failed`, a body's own requirements (`Req`), and
  the arrays (`anew`, `aset`, `aget`, `apush`, `aite`, `alen`, a
  loop's `ainit` and `anext`, a hash's `Part.arr`). Outside the file
  they appear in `KernelProps.lean` (the cases of `evalNode`), in
  `Bridge.lean` (one line) and in `tests/meaning` (four hand kernels
  held to functions: `rpow` with a stop, `sortUnique` and `layer` with
  arrays). The reader does not import the file; `Check`, `Refine`,
  `Loop`, `Frame`, `Call`, `Sound` and `Gen` name none of it, and
  `KernelProps` says so: "An array, a stop and a failure have no
  lemma here".

### The reader down to `Kernel.lean`

`Prog.comp` would write `Kernel.Node`s, and `fore` a loop whose body
has `stop` and requirements of its own.

| | Stays, goes or is written again | Lines |
|---|---|---|
| `Lang.lean` | **stays as it is.** It is what is read of a kernel written with `Build`, and 12 sources are (`math` 5, `tests/control` 3, `algebra`, `babyjubjub`, `calldata`, `tests/straight` 1 each). Nothing trusted changes: of a function read, what is read is the function, `Plain.lean` and `Evm.lean` | 0 |
| `Bridge.lean` | **stays**, for those 12. A kernel read from a function no longer goes through it, and its generated file loses `upBody` and `outcome_src` | 0; `Gen.lean` 60 to 100 |
| `Expr.lean`: `Prog.comp`, `Flat`, `plain_ok` | **written again** over `Kernel.evalNode`. The 18 nodes of words are the same and `KernelProps` has their cases, so most of it is the same proof over another type | 1,100 to 1,400 touched, few new |
| `Do.lean`: the flag | **goes**: about 900 lines. In its place `fore` as a loop that stops and fails, and that `Dp.run` of it is `Kernel.turns` of that body, which is nearly the definition (`turns` stops where the body says, as `loopExc` does) | 250 to 400 new |
| `Do.lean`: the rest (`loop`, `forl`, `join`, `call`, `fits`) | stays, restated with `Expr.lean` | in the 1,100 to 1,400 |
| `KernelProps.lean` | **grows**: a stop and a failure get the lemmas they have not (bound, congruence, what `turns` is after a stop) | 150 to 250 |
| `Refine.lean`: `body_rel`, `loops_rel`, `refine_outcome` | **written in part**: the upper check has to take a body with `stop` and requirements, in the source and in the kernel of words, so the optimizer's kernel carries them too (`words.rs`) | 300 to 500, and 100 to 200 of Rust |
| `loop_leaves` | **written again, shorter.** Today it proves the turns left keep the state (`frozenOk`, `keptAt`, `slotStop`); with a loop that stops by its meaning there are no turns left to speak of. The check that the code's exit is the body's `stop` remains | 320 to about 200 |
| `loop_stops` | **goes**: 180 lines with its section, no artifact takes it, and `control-flow.md` already has it as a case of `loop_leaves` | -180 |
| a `throw` in a turn | **a new rule**: today the revert is a requirement after the loop on the flag, tested where `revert_sound` knows it. A body that fails needs the lower checker to say a REVERT inside a turn is the kernel's failure there (`Step.fail`) | 150 to 250, with a mutant; its users are `tests/do`'s four and `rpow` |
| the generated files | each of a kernel read from a function is written again (most of the 81; not counted apart); the code of each is the same bytes | a `regen` each |

In all 2,500 to 3,500 lines touched and about 300 to 600 fewer at the
end, in the proofs of the reader and the two checkers; nothing in
`Lang.lean`, `Plain.lean` or `Evm.lean`, and `Check.lean`'s rules for a
straight line untouched. What it buys by itself: one meaning of a
loop that ends early where there are two (the flag's, and the code's
by `loop_leaves`), and the flag off the stack, where it is a slot of
the state and a mask on each output of a turn. **What the flag costs
in gas is not measured**: the first user's `rpow` loses to solc by
2.27 and how much of that is the flag is not known.

### Do the arrays ask for it anyway

Yes for the first half, no for the second. An array is a node of
`Kernel.lean` alone: giving `Lang.lean` arrays would put them in what
is read. So the stage that builds arrays has to have `Prog` write
`Kernel.Node`s, which is the 1,100 to 1,400 lines of `Expr.lean`, and
has to give the checkers lemmas past words. `Ended` is not asked for
by an array as such. But the functions arrays are for use both: of
the four hand kernels of `tests/meaning`, `layer` has arrays and a
stop and a requirement in its body, `rpow` a stop and a requirement.

### Recommended

1. Not as a stage of its own now. It moves no bar's figure that is
   known, and it writes every artifact file again.
2. First a measure, by hand as row 1 was: `rpow` with its flag taken
   off the stack, beside what is built. If the flag is a small part
   of the 2.27, the reason for the change is the arrays and nothing
   else.
3. When arrays are built, in this order, each a stage that ends with
   every artifact rebuilt to the same bytes: `Prog.comp` to
   `Kernel.Node`s, words only; then `stop` and failure, the flag and
   `loop_stops` deleted; then arrays. The first is the one the
   arrays cannot do without, and done alone it changes no meaning.

### Which function is written out: forms, and how they grow

`plain_kernel f placing` reads one form a function, and the optimizer
lays out each whole. Measured on the plain `sphincs`: the source
alone 222 s; with four forms 1,486 s, 41 s of it the reading; one
form more is about 300 s. One function at a time is n + 1 builds,
every pair n(n - 1)/2 more, every subset 2^n. And each form is laid
out from nothing, though a function not touched by it has the same
body in each.

| | Forms of the reader (built) | Written out in the optimizer (not built) |
|---|---|---|
| what is proved | each form against the function, by the reader, as `placed` and `by4` are | one reading; a certificate that a call's site is the callee's body, checked in the upper check (`inlineOk`, `Refine.lean`) |
| rules of a checker | none | one, with two users to find; a draft of 660 lines exists, not compiled; 700 to 1,250 with `Gen` and the optimizer |
| what can be chosen | a function everywhere or nowhere; subsets by the forms given | each site by itself, any subset, in one build |
| builds | n + 1 and up | 1, with the search inside it |
| where it fails | a form not laid out is no candidate, and nothing says what would have been (`forsTree`; `chain` by hand) | the same layouts fail, inside one build |

Recommended: keep the forms, and take two small things before a rule.

- Lay a function out once for all forms that leave it alone: a cache
  by its lowered body and options in `emit_unit`'s caller, untrusted,
  100 to 150 lines. Estimated effect on the plain `sphincs`: a form
  costs the functions it changes, 60 to 150 s for 300.
- After the forms one at a time, one build more of all that gained
  together: n + 2 builds, no subsets.

The rule in the optimizer is worth its cost when a function needs a
choice by site (a callee written out in a hot loop and called
elsewhere), or when n passes what n + 2 builds can carry, about
eight at these times. No held-out function asks for either yet: in
`sphincs` all 64 sites of `chain` are alike, and what kept its form
from the estimate was the layout, not the choice.

### Decided, 2026-12-09

- The change of the reader's target is not a stage of its own: it is
  the first two steps of the stage that builds arrays, below.
- Until then nothing more is built on the flag: no REVERT in place,
  no way out inside a join, no other place for the done word.
- The forms stay as they are. The cache of a function's layout and
  the build of all that gained together are not added now.

## The order toward the Tornado verifier, proposed 2026-12-09

A proposal; nothing here is built. The lines are those of the tables
above and of `../archive/stark-verifier.md`'s stages, estimates all; the second
figure doubles the first, as the estimates so far have asked.

**Before each step, one thing measured by hand**, in a scratch copy,
with no rule and no proof, as row 1 of the plain `sphincs` was:

| | Step | Measured by hand before it | Lines | Ends when |
|---|---|---|---|---|
| a | `Prog.comp` writes `Kernel.Node`s, words only | one proof file of `tests/do` (`pow`) written by hand over `Kernel.lean`, without `upBody` and `outcome_src`: its build time and peak beside today's. The step changes no code, so what can go wrong is the check | 1,100 to 1,400 touched in `Expr.lean` and `Do.lean`, 60 to 100 in `Gen.lean`; 2,300 to 3,000 doubled | every artifact of a kernel read from a function is the same bytes (`make rerun` names none), `make check` passes within a tenth of its time before, and no generated file of such a kernel names `Bridge` |
| b | A stop and a failure: the flag and `loop_stops` go | held-out `rpow`'s code with the flag taken out by hand: no slot of the state, no mask on a turn's outputs, the REVERT where the test is. Run beside the 7,447 built and Solady's 3,274 (`evmrun call`, `evmrun split`) | 900 lines of `Do.lean` go, 250 to 400 new; `KernelProps` 150 to 250; `Refine` 300 to 500 and 100 to 200 of Rust; `loop_leaves` 320 to about 200; a rule for a REVERT in a turn 150 to 250 with its mutant; 1,900 to 3,200 doubled | `tests/do`'s four loops that stop and held-out `rpow` are rebuilt with their theorems, none dearer on any path; every other artifact the same bytes; the mutant is refused; `rpow`'s figure is within a tenth of the hand measure |
| c | Arrays: an array in a loop's state, with a count | `sortUnique` of `tests/meaning` as code written by hand, the array in memory in place, beside the baseline's `_sampleQueryPositions` (24,320 to 51,209): what the bound on an index costs where it is tested and where a fact removes the test | 900 to 1,400, 1,800 to 2,800 doubled (`../archive/stark-verifier.md`, stage 4); what an ordinary function writes an array with is added to `Plain.lean`, a change to what is trusted, of about 8 lines: **asked for and approved before the file is edited**. The array's place is designed as a region of memory with row 5 of `layout.md` in the same machine: calldata copied once (`CALLDATACOPY`) and the bytes of a hash fixed before a loop written once are regions the checker knows by the same facts, not a second mechanism beside the array's | the queries (sampled, sorted, duplicates dropped) and `batchInv` are built and proved and compared with the baseline's functions, losing rows beside winning ones; a kernel under `tests/` has an array in a loop's state; the new place in the checker has a mutant and two users |

What each hand measure decides. Before a: if the proof file over
`Kernel.lean` is slower to check than today's, the shape of the
generated file is settled first (`kernel-check.md`), in that file
alone. Before b: if the flag is under a third of the 4,173 between
`rpow` and Solady, step b is done for the arrays' sake and the gas
is looked for elsewhere (a turn that computes every side). Before c:
if code written by hand does not beat the baseline's function, the
layout of an array is designed again before a rule is.

**The measure before a, taken 2026-12-10** (scratch, `/tmp/adder-dx`;
nothing of the repository changed). `tests/do`'s `PowArtifact.lean`
beside the same file written by hand over `Kernel.lean`: `src_ok`,
`outs_ok` and `reqs_ok` of the kernel's nodes as `Kernel.Node`s, `runs`
stated over `Kernel.outcomeOf` with no `outcome_src`, no `upBody` and
no `upNode`, and a file standing for the reader that hands over the
nodes and the outcome. Each `LEAN_NUM_THREADS=3 /usr/bin/time -l lean
<file>`, three runs, in turn:

| | Seconds | Peak of the process |
|---|---|---|
| the file as generated today | 28.0 to 29.1 | 2,303 to 2,400 MB |
| by hand, the nodes written out (a literal of 1,188) | 25.8 to 26.0 | 2,053 to 2,182 MB |
| by hand, the nodes computed where they are named (`compile` and a map) | 29.9 to 30.5 | 2,301 to 2,402 MB |

The hand file builds and its `function` rests on `propext` and
`Quot.sound`. So the check does not get slower or larger for being
stated over `Kernel.lean`: it is within a tenth either way, and which
way is where the nodes come from, not the bridge. The generated
file's shape needs nothing first. What step a can take with it: the
reader declaring the kernel's nodes as a literal it ties to the
function once, for a tenth off the file's time and 0.2 GB. Not
measured: a kernel with a loop or a call, whose bodies go through
`upBody` and `Agree` today (`pow` has none), and `refine_outcome`
still names `upReqs`, which the library and not the file would
restate.

**Step a, built 2026-12-10.** `Prog.comp` writes `Kernel.Node`s, over
words alone: a loop is `.loop b count init [] (.res j)` or `(.word j)`,
a call `.call f args [] (.res j)` or `(.word j)`, a body `.plain nodes
next`, and what is required `upReqs` of the pairs it was. `f.kernel` is
a `Kernel.Compiled`, and the reader's theorems are `f.kernel.denote cd
= …` and `f.kernel.outcome cd = …` (`Kernel.lean`: `Compiled.denote`
is new, `upReqs` moved there from `Bridge.lean`, `downReqs` is its
way back). `Do.lean` and `For.lean` are not touched: they stop at
`Prog`.

- **Lines.** `Expr.lean` 227 added and 200 removed (`git diff
  --numstat`), where the estimate was 1,100 to 1,400 touched:
  `KernelProps.lean` already had each lemma the proofs name (`den_add`
  … `den_wcall`, `loopsBelow_at`, `outcomeOf_cons`), so 211 names took
  `Kernel.` before them and the rest is the loop and call nodes, the
  bodies and `kernelOf`. `Gen.lean` 131 added and 56 removed,
  `Export.lean` 73 and 10, where 60 to 100 were estimated for `Gen`.
- **`Gen` and `Export` take either kind** (`Source`, `Exports`: a
  kernel written with `Build`, or a `Kernel.Compiled`), so a runner
  file is what it was. For a kernel read, the file names
  `K.nodes`, `K.bodies`, `K.outs`, `(downReqs K.requires)`, states
  `Runs cd code (K.outcome cd)` and ends with `rw [show upReqs
  (downReqs K.requires) = K.requires from by decide +kernel]` where
  `outcome_src` was. For one written with `Build` the file is the same
  text byte for byte: the 17 such files did not change.
- **A contract of functions read** was `Contract`, a list of `Build`
  kernels, and `dispatch`. It is `Kernel.Functions` and
  `Kernel.dispatchOf` (`Expr.lean`), with `dispatchOf_skip`, `_hit` and
  `_none`: `algebra`'s `mixed` and `starknet`'s `column`, whose
  theorems name `Kernel.dispatchOf` now. `babyjubjub`'s contract, of
  `Build` kernels, is as it was. A contract is of one kind.
- **Ends.** No generated file of a kernel read names `upNode`,
  `upBody`, `outcome_src` or `den_src` (`grep` over the 82 files under
  `tests/` and `examples/`: the 17 that do are the `Build` kernels',
  the 65 others were written again), kernels with loops and calls
  among them (`tests/control`, `poseidon2`, `sphincs`). The 103 graphs
  the Makefiles export are the same bytes as before the step but one,
  held out, that was stale (`sphincs-plain-row1`'s `verify-chain`,
  whose directory's `regen` did not run to its end before either: not
  shown to be the same). `make rerun` from those graphs: every
  artifact byte for byte, 657 s four at a time (2,491 s one at a
  time), 2,206 MB a process, 3,796 MB together.
- **Time.** `PowArtifact.lean` as `Gen` writes it now: 29.6 s,
  2,296 MB (`/usr/bin/time -l lake env lean`, one run), beside 28.0
  to 29.1 s before: the same within a tenth, as the hand measure said
  of nodes computed where they are named. `make check` from nothing
  (Lean's build outputs of the library and of every package removed,
  two directories at a time): 870 s, 3,002 MB a process, 7,661 MB
  together (the watch script), beside 1,429 s, 3,000 MB and 5,201 MB
  one directory at a time before the step. The two differ in the
  step and in the Makefile at once, and the earlier run kept the
  library's build: what is the step's alone is the file above.
- **Not done: the nodes as a literal.** The tenth it would take off a
  proof file asks the reader to evaluate each kernel it declares and
  tie it to `Prog.kernel` by a `decide` of its own (`ToExpr` for the
  nodes, and a check per form declared, used by an artifact or not),
  which moves the cost to the source file and adds to every
  `plain_kernel`. Left until a file's time asks for it.
- **What changed in what is read**: nothing in `Lang.lean`,
  `Plain.lean`, `Evm.lean` or `Check.lean`. A theorem of a function
  read states the function, as before. A contract's theorem of
  functions read states `Kernel.dispatchOf`, and each function by its
  `outcome` theorem.

**After the arrays**, by what the Tornado call spends (2,330,568:
quotients 955,027, the evaluator's body 519,163, FRI 440,074, the
trace's Merkle paths 278,780):

1. An array through a call, and the Merkle paths: the smallest of
   the four, and the first piece whose baseline is a function as it
   is (`../archive/stark-verifier.md`, stage 5).
2. The quotients: `computeMultiPointFriAnswers`, with a search that
   appends, and `indexToPointFast`. Two fifths of the call.
3. FRI: `friLayer` with `rebuild`, `fold`, `evalLine`.
4. The evaluator a contract of its own, in loops over an array: its
   body is 20,120 bindings written out, and what is measured before
   it is the proof file's size at that count.
5. `WideFibVerifier.verify` whole, then `Poseidon2TornadoVerifier`.

**What a function by cases gives `indexToPointFast`** (`reader.md`,
"A count with a bound"): as built, nothing. The function is a loop
of at most eight turns that ends when what is left of the index is
zero: a `for` with a `break`, whose count is not known before it
runs, and it returns two numbers. What it asks for is the other
half of the same idea: a `for` of a written bound with a `break`
read as that many copies, each followed by its test, the ways out
joined after the last. No flag, no count, no loop: the reader
already writes out a loop of a written count, and a way out of a
copy is a choice joined later, which it reads. Estimated from the
chain, where a turn's bookkeeping was 54 of 117: 40 to 55 a turn,
so 160 to 220 a call at the four turns the baseline's comment gives
for sizes to 2^14, of a function called once a query and a layer.
Not measured: the function is not built, and its baseline figure
alone is not in these notes. If the count were computed first (the
nibbles above the lowest that is not zero) the cases would apply as
they do to a chain, but that is another function than the source's.

## Step b: measured by hand and designed, 2026-12-10

Nothing of the repository's code changed. The gate before step b
("The order toward the Tornado verifier"): held-out `rpow` with the
flag taken out by hand.

### The measure

Scratch, `/tmp/adder-dx/rpow`: `asm.pl`, an assembler of forty lines,
and two codes written by hand. `noflag.asm` is what step b is to
give: the loop's state is `x`, `z`, `y` and the count of 256 turns
(no flag), nothing a turn computes is masked, each `throw` is a
REVERT where its test is, the `break` a jump past the loop.
`nocount.asm` is the same with no count: the loop ends where `y` is
0 and nowhere else, which step b does not give.

Every figure is `evmrun` (revm, Osaka, execution gas) over
`out/inputs.txt`, 5,000 calls, 3,934 that return and 1,066 that
revert (told apart by `evmrun call` on the baseline); each code
agrees with the baseline on all of them (`evmrun diff … 3 0 67b870af
in:<file>`). A turn is `evmrun call` at `y` = 2^9 and 2^17, and at
2^9 - 1 and 2^17 - 1, the difference over 8, with `x` 1.000000001e18
and `b` 1e18.

| | Solady (solc) | `rpow` as built | by hand, no flag | by hand, no flag and no count |
|---|---|---|---|---|
| bytes | 208 | 377 | 156 | 147 |
| mean of all | 3,274 | 7,447 (2.27) | 3,625 (1.11, **loses**) | 3,059 (0.93) |
| mean where it returns | 3,894 | 8,903 (2.29) | 4,349 (1.12, **loses**) | 3,663 (0.94) |
| mean where it reverts | 986 | 2,070 (2.10) | 952 (0.97) | 827 (0.84) |
| a turn, the bit of `y` clear | 131 | 417 | 159 (**loses**) | 125 |
| a turn, the bit set | 228 | 428 | 261 (**loses**) | 227 |
| `y` = 0 or 1, no turn | 286 | 581 | 125 | 121 |

Where it returns, by kind (`evmrun split`):

| | computing | copies needed | SWAP, POP, other copies | branches and loops |
|---|---|---|---|---|
| Solady | 986 | 967 | 545 | 1,394 |
| as built | 1,246 | 1,651 | 1,802 | 4,202 |
| no flag | 1,177 | 1,090 | 836 | 1,245 |
| no flag, no count | 1,056 | 970 | 652 | 983 |

**The flag's share.** Between `rpow` as built and Solady there are
4,173 (7,447 less 3,274). The hand code with no flag takes 3,822 of
them, 92 in 100. That is a bound from above: the hand code is also
laid out by hand. From below, one turn with the bit clear read in
`evmrun trace` (417 gas, each instruction given a reason by hand, an
estimate of where the measured gas goes): 115 are tests of the flag
repeated before each statement of the turn (seven JUMPI with their
targets, where the function tests three things), 86 the upkeep of the
flag and the joins those tests make (values put back, the flag set to
0, four JUMP), 20 the other side of the `if` computed before its test
(`z * x` and its rounding, in a turn that does not use them), and 196
what the function asks (159 by hand). So 201 of the 286 a turn loses
to Solady are the flag's, 70 in 100; the gate was a third.

**What is left without the flag** (by hand, 351 over Solady in the
mean, 28 and 33 a turn): the count. The source's loop is `for _ in
[0:256]` with a `break`, the library's is `for {} y {}`; the count
costs 34 a turn (159 less 125) and with it gone the hand code is
under Solady on every row. Taking it out is not step b: it asks for
the fact that the `break` comes before the count ends (`y` halves
each turn, 256 turns are enough for a word), which is the reader's
`upto` in another shape. The other side of an `if` computed first (20
a turn as built) is the optimizer's choice, not the flag's, and may
stay after b.

### What step b changes, by file

The meaning is there already and is not touched: `Kernel.lean`'s
`Body` has `requires` and `stop`, `turn` is `Step.go`, `stop` or
`fail`, `turns` ends where a turn does, and `Req.ran` asks about a
loop that failed (`asksAll`). No line of `Lang.lean`, `Plain.lean`,
`Evm.lean` or `Check.lean`; what is read of a function read stays the
function. Lines are estimates, the second figure the first doubled.

| File | What | Lines |
|---|---|---|
| `Do.lean` | the flag goes: `fore` as a loop of the kernel that keeps a word saying done, its bounds, and that the two are the same (the sections at 198, 608 and 1743), about 900 to 1,100 lines. In their place `fore` writes a body with `requires` (one for each `throw`: a node that is 1 on every way that does not reach it) and `stop` (the `break`s reached), `next` the state at the way out taken, and after the loop's node `.ran`; and that `Dp.run` of it is `Kernel.turns` of that body | 250 to 400 new; 500 to 800 |
| `Expr.lean` | `Prog.comp_ok` knows bodies as `.plain` (`Known`). It has to take a body that asks and stops and an outcome that is the loop's failure. **The least known part**: the estimate of step a for this file was five times what was written, this one may err the other way | 300 to 500; 600 to 1,000 |
| `KernelProps.lean` | a stop and a failure get lemmas: what `turns` is after one, congruence, the bound | 150 to 250 |
| `Loop.lean` | `loop_stops` and its section go (about 180 lines; its one user is held-out `rpow`). `loop_leaves` is written again without the turns left (`frozenOk`, `keptAt`, `slotStop` go): about 320 to 200. New, a rule for a REVERT in a turn: the code reverts with the bytes of the body's requirement that fails there, which is `Step.fail`, the loop's failure, and by `.ran` the kernel's outcome. With a mutant | 150 to 250 new; 300 to 500 |
| `Refine.lean` | `body_rel`, `loops_rel` and `refine_outcome` take bodies that ask and stop on both sides, and `.ran` among what is asked (`reqsOk` is of pairs today) | 300 to 500; 600 to 1,000 |
| `Gen.lean`, `Export.lean` | a body's `Q` and `S` lines in the graph text (a body with neither prints as today, so every other graph is the same bytes); the plan's lines for a REVERT in a turn and a way out, `STOP` goes; `Src.ofRead` and `Exports` stop refusing what is asked beyond pairs | 150 to 250 |
| `src/` | `graph.rs` and `words.rs` carry a body's requirements and stop; `lower.rs`'s `stops` (the flag by its shape) goes; `codegen.rs` lays a requirement of a body out as a branch to a REVERT and a stop as a jump out, each test once, and prices them (`<name>.gas`) | 200 to 400 |
| `tests/do`, held-out `rpow` and `draw` | rebuilt: `sum-until`, `first-over`, `mix-until`, `sum-odd` take `loop_leaves` today, `draw` too, `rpow` takes `loop_stops` | a `regen` each |

In all 1,500 to 2,500 new or written again and about 1,100 to 1,300
gone, 3,000 to 5,000 doubled.

**One thing decided here, to be probed first in the next turn.** A
`break` or a `throw` in the middle of a turn leaves the kernel's
`next`, `stop` and requirement nodes as choices (`ite` on the tests
passed so far): the masks stay in the meaning. They must not stay in
the code: a turn is laid out by its ways (`ways_sound`,
`choose_sound`, built 2026-12-09), each test once, and on a way the
choices are their arms. The hand code is that layout. If the
optimizer instead tests a condition again at each node that names it,
as it does the flag today, the 115 a turn come back under another
name. So the first thing built is `rpow`'s kernel in the new form
laid out by the optimizer with no proof, and its turn counted: one
JUMPI for each test the function writes and one for the loop.

### Ends when

- `Do.lean` has no flag and `Loop.lean` no `loop_stops`; no trusted
  file and no line of `Check.lean` changed.
- `tests/do`'s four loops that stop and held-out `rpow` and `draw`
  are rebuilt with their theorems (stated of the functions, as
  today; `propext` and `Quot.sound`), none dearer on any path.
- `rpow`: within a tenth of the hand measure, so a mean of 3,988 or
  less over `out/inputs.txt`, 175 and 287 or less a turn; reported
  beside Solady's 3,274, where it still loses by the count.
- Every other artifact is the same bytes (`make rerun`), every graph
  of a kernel with no `break` and no `throw` the same text.
- Mutants refused: a REVERT in a turn with other bytes, one where no
  requirement of the body fails, and a way out whose state is not the
  turn's `next`. The new rule's users are `tests/do`'s loops that
  raise and `rpow`.
- `make check` and `make heldout` pass, with both peaks.

Corrected here: the table of "The reader down to `Kernel.lean`" says
no artifact takes `loop_stops`. None under `tests/` or `examples/`
does; held-out `rpow` does.

## Step b-1: the optimizer lays out a body that asks and stops, 2026-12-10

Step b in two turns. This one is `src/` alone: nothing under `formal/`
changed, `Gen` reads none of the new lines, and the code below has no
theorem. It closes the risk named above ("One thing decided here"):
whether the optimizer tests a condition once.

### What `src/` reads and writes

**The graph text.** In a body, before its `N` line: `Q node[:hex] ...`,
the nodes the turn requires to be nonzero with the bytes each reverts
with, and `stop <node>`, the node that is nonzero where the turn is
the last (`S` is `Lt` already). In the kernel's `Q` line, among its
requirements at the place it is asked: `ran:<node>`, a component of a
loop asked not to have failed, and `ranif:<c>:<node>`, the same asked
only where node `c` is nonzero. A body with neither line is read as
before, and written as before: `Body::plain`, `Body::ends`.

**The form expected** is `Kernel.lean`'s, the masks in the meaning: a
requirement is 1 on every way that does not reach its `throw` (`T brk
1 ok`), `next` is the state at the way out taken (`T brk old new`),
`stop` is the test of the `break`. `lower_body` lowers the
requirements and the stop with the turn's choices as branches (not
masks), and `Asking` and `steps_of`, built 2026-12-09 for a function's
requirements, find each test once: a requirement under a choice is
tested on that side, a choice on a test already settled is its arm.

**What is written.** `<name>.ir`: the body's `Q` and `stop` lines
before `N`, the kernel's `Q` with `ran:` or `ranif:`. `<name>.facts`:
`Q <entries>` and `S <entry>` after a body's `N`, `ran` or
`ranif:<entry>` in the kernel's `Q`. `<name>.plan`: `LEAVES stop`
where the loop is left by its body's stop and not by a flag of its
state, then `LEAVE` and `OUT` as `loop_leaves` has them, and `REQUIRE`
and `REVERT` among the turn's pieces. All of these are for step b-2 to
settle: `Gen` and the checker read none of them yet.

**The price.** A REVERT in a turn is a way through the code like any
other, and `evmrun cost` holds a call to `spent` less the turns its
loops took. So its mark in `<name>.gas` is what the code spends up to
the turn's head and from there to the REVERT, less a whole turn (the
runner counts the turn the call did not finish): `Mark::Revert` may be
below zero, and `lay_loop` moves the marks of its turn by that much.

**Kept.** `lower.rs`'s `stops`, the flag found by its shape: `Do.lean`
still writes it, and it goes with the flag in b-2.

### `rpow` in the new form

`/tmp/adder-dx/rpow/rpow-new3.graph`, written by hand from the
source: the loop's state is `z`, `x`, `y`, `half` and `b` with a count
of 256, two requirements (`RPowOverflow`), `stop` where `y` is 0, and
`ranif` under `x`. `adder lean` gives 224 bytes. Every figure is
`evmrun` as in "The measure", the same inputs and the same calls for
a turn. `evmrun diff`: all 5,000 agree with the baseline, each at its
model's price. `evmrun cost … path:any`: the model agrees, 3,934 calls
that return, 1,066 that revert, 82,753 turns.

| | Solady (solc) | `rpow` as built | by hand, no flag | the optimizer, new form |
|---|---|---|---|---|
| bytes | 208 | 377 | 156 | 224 (**loses** to both) |
| mean of all | 3,274 | 7,447 | 3,625 | 3,554 (1.086, **loses** to Solady) |
| mean where it returns | 3,894 | 8,903 | 4,349 | 4,256 (1.093, **loses** to Solady) |
| mean where it reverts | 986 | 2,070 | 952 | 963 (0.977; **loses** to the hand code) |
| a turn, the bit of `y` clear | 131 | 417 | 159 | 163 (**loses** to both) |
| a turn, the bit set | 228 | 428 | 261 | 244 (**loses** to Solady) |
| `y` = 0 or 1, no turn | 286 | 581 | 125 | 189 (**loses** to the hand code) |

The bar was a tenth over the hand code: 3,988, and 175 and 287 a
turn. Met: 3,554, 163 and 244. Where it returns (`evmrun split`):
computing 1,145, copies needed 1,090, SWAP, POP and other copies 580,
branches and loops 1,439.

**The tests of a turn** (`evmrun prof cd:` at the four values of `y`,
the JUMPI run, the difference over 8): 4 with the bit clear (the
`break`, the first `throw`, the bit, the loop) and 5 with it set (the
second `throw`). The function writes four tests, the second `throw`
inside the `if`; the turn's code holds five JUMPI. No test is made
twice. A turn with the bit clear also runs one JUMP, past the side it
does not take, which the hand code has not: the 4 it loses there.

### Found: the order of the text decides the layout

The same kernel written with the first requirement's nodes after the
choice on the bit (`rpow-new.graph`) is laid out worse: mean 3,742,
turns of 183 and 245, 1,085 where it reverts. There the second
requirement is tested as a word chosen after the two sides meet, one
more JUMPI in a turn with the bit clear, and the product of the other
side is computed before the first requirement is tested. Under the
bar of a mean, over it on a turn with the bit clear (183, the bar
175). The rule is that order which changes gas is a defect, and this
is one, open: the requirements are tested in the order of the `Q`
line, and a requirement whose nodes come after a choice is not moved
into its side. The reader writes a function in its own order, which is
the order of `rpow-new3.graph`, so b-2 is expected to meet the figures
above; it is to be measured there, not taken from here.

### Tests, and what was run

Six unit tests (`graph.rs`: a body's requirements and stop, `ranif`
among a kernel's requirements, a body with neither; `structured.rs`:
a turn that stops and requires has three JUMPI, `LEAVES stop`, one
`REQUIRE` and one `REVERT`, a `revert` line in its model and the lines
of its kernel of words; the same turn with neither is one JUMPI and
none of those lines; a loop that may fail and that nothing reads is
refused). `make test` passes. `make rerun DIRS="tests/do tests/control
tests/hash"`: every artifact is rebuilt byte for byte (394 s, the
largest process 1,596 MB, all together 2,006 MB). The whole `make
rerun` and `make check` wait for the end of b-2.

### Not done

- No proof, no `Gen`, no rule: all of b-2. The plan's and the facts'
  new lines may change there.
- A loop that may fail and that nothing reads is refused by
  `words.rs`: its `ran` has no loop node of the kernel of words to
  name.
- `FGraph::eval` and the text written back (`to_text`) know nothing
  of a body's requirements or stop.
- A turn with several `break`s has one `stop` node, a choice among
  their tests; only one `break` was laid out.
- The count stays: 34 a turn by hand, the whole of what is lost to
  Solady ("What is left without the flag").
- The JUMP of a turn with the bit clear, and the 64 bytes over the
  hand code.

## Step b-2: the reader writes a body that asks and stops, 2026-12-10

Step b's second turn: the Lean side, and what of `src/` waited for
it. A `for` with a `break` or a `throw` is read into a loop of the
kernel whose body requires and stops, and the flag is gone from every
layer. No line of `Lang.lean`, `Plain.lean`, `Evm.lean` or
`Check.lean` changed (`git diff --stat` over the four: nothing), and
no theorem's statement.

### What changed, by file

| File | What | Lines (`git diff --stat`) |
|---|---|---|
| `KernelProps.lean` | a body of words that asks and stops (`Body.ends`): `turn_ends`, `turns_go`, `turns_stop`, `turns_fail`, and what a kernel that asks a loop to have run does (`outcomeOf_ran`, `outcomeOf_ranIf`, `outcomeOf_nonzero`) | +142 |
| `Loop.lean` | `loop_stops` and its section are gone, with `frozenOk`, `keptAt`, `slotStop`, `startsZero` and `stopOk`. `loop_leaves` is of `Body.stop`: a path of a turn knows how its tests came out (`knowsOk`), a way out is held to the exit where the stop is known not zero (`leaveOk`), the turn's end where it is known zero (`goesOk`) | 1,058 lines to 926 |
| `Sound.lean` | `revert_in`: a REVERT inside a turn, with the bytes of the body's requirement that is known to fail there | +187 |
| `Refine.lean` | `body_rel`, `loops_rel` and `refine_outcome` take bodies that ask and stop on both sides (`endsOk`, `turn_ends_rel`), and `.ran` and `.ranIf` among what a kernel asks (`refine_asked`) | +356 |
| `Expr.lean` | `Prog.loopE`: a loop whose turn gives a word that says stop, a word for each requirement and the next state. Its meaning is `loopMay`, a result or the bytes raised; `Prog.comp` writes the body `.ends` and asks `.ran`, or `.ranIf` under the tests around the loop; `Prog.comp_ok` proves the two the same | +506 |
| `Do.lean` | the flag is gone: `Dp.fore` has no word that says done and no table of codes. A turn's requirements are `Dp.asks`, each 1 on every way that does not reach its `throw`; `fore_turns` ties `loopExc` to `foreMay` | 2,743 lines to 2,479 |
| `Read.lean`, `ReadTest.lean` | a `for`'s state starts at variable 0 | 41 and 4 |
| `Export.lean`, `Gen.lean` | a body's `Q` and `stop` lines and a kernel's `ran:` and `ranif:` in the graph text; the plan's `LEAVES stop`, `LEAVE` and a `REVERT` in a turn; the facts' `Q` and `S` of a body; the mutants below. `STOP` is read nowhere | 55 and 1,003 |
| `src/lower.rs` | `stops`, the flag found by its shape, and `Lowered::stop` are gone | -32 |
| `src/codegen/structured.rs` | the head's test of a word that says done, its stub, the plan's `STOP` and `LEAVES <slot>` are gone; a turn is laid out once, not once for each way to stop | 160 |
| `src/graph.rs`, `src/words.rs` | what a turn's requirements need comes first in the copy that is lowered (below) | 23 and 9 |

### Found: two things the reader's text asked of the optimizer

The reader's `rpow` was not the hand graph of b-1 (`rpow-new3`), and
`adder lean` first refused it, then laid it out worse.

- **The stop is a choice of numbers.** A `break` under a test is
  read as `ite(test, 1, 0)`, where the hand graph named the test.
  The layout never computes the stop (the branches that leave stand
  for it, `leaving`), and `sign` already reads such a choice by its
  test; but the choice, read by nothing, was met in the order with no
  sides and the emitter panicked (`structured.rs`, `fork`). It is
  skipped now. The kernel of words keeps the stop as the choice, so
  `endsOk` compares the two stops as written.
- **The requirements stand at the end of the text.** The reader
  writes what a turn asks after what it leaves: the order b-1 found
  to be laid out worse (`rpow-new.graph`), and the reader's first
  `rpow` was that code to the byte count and the mean: 224 B, 3,742,
  183 a turn with the bit clear, over the bar of 175. A requirement
  is a root of the body and not a node among the others, so where
  its nodes are written is not an order the source gave. The shared
  copy (`FGraph::ordered`) now puts what each requirement of a turn
  needs before what only the rest needs, the first asked first. Of a
  kernel's own requirements it changes nothing: their nodes stay
  where they are written (the defect is open there, `testing.md`).

With both, the reader's `rpow` is `rpow-new3`'s code byte for byte
(`cmp artifacts/rpow.hex /tmp/adder-dx/rpow/new3/rpow.hex`).

### `rpow`, read from the function and proved

`make regen` in `.context/heldout/rpow`: 61 s, the largest process
1,552 MB, all together 1,553 MB. `rpow_bytecode` is stated of the
function as before and depends on `propext` and `Quot.sound`. Every
figure is `evmrun`, the inputs and calls of "The measure"; the turns
are those measured in b-1 of the same bytes.

| | Solady (solc) | `rpow` with the flag | by hand, no flag | `rpow` read and proved, b-2 |
|---|---|---|---|---|
| bytes | 208 | 377 | 156 | 224 (**loses** to Solady and the hand code) |
| mean of all | 3,274 | 7,447 | 3,625 | 3,554 (1.086, **loses** to Solady) |
| mean where it returns | 3,894 | 8,903 | 4,349 | 4,256 (**loses** to Solady) |
| mean where it reverts | 986 | 2,070 | 952 | 963 (**loses** to the hand code) |
| a turn, the bit of `y` clear | 131 | 417 | 159 | 163 (**loses** to both) |
| a turn, the bit set | 228 | 428 | 261 | 244 (**loses** to Solady) |
| `y` = 0 or 1, no turn | 286 | 581 | 125 | 189 (**loses** to the hand code) |

The bar: 3,988 or less, 175 and 287 a turn. Met: 3,554, 163 and 244.
`evmrun diff`: 5,000 inputs agree with Solady's code, 1,066 of them
reverting, each call at its model's price; `evmrun cost … path:any`
agrees (82,753 turns). Against the artifact with the flag, call by
call (`evmrun diff <old> <new> … each`): dearer on none, cheaper on
3,783, the same on 1,217 (`x` = 0: 75 gas in both).

### `tests/do` and `draw`

`make regen` in `tests/do`: 110 s, the largest process 1,681 MB, all
together 5,285 MB. Of its graphs and artifacts only the four loops'
changed (`git status`, and `cmp` of each `out/*.graph` with the text
kept from before). Old against new on the 5,000 calls of
`out/stop.txt`, `evmrun diff <old> <new> … each`:

| | bytes | mean gas | calls dearer | calls cheaper, by at most |
|---|---|---|---|---|
| `sum-until` | 153 to 116 | 407 to 314 | 0 | 5,000, 290 |
| `first-over` | 102 to 94 | 372 to 350 | 0 | 5,000, 56 |
| `mix-until` | 130 to 122 | 738 to 707 | 0 | 5,000, 88 |
| `sum-odd` | 172 to 131 | 528 to 411 | 0 | 5,000, 379 |
| `draw` (held out) | 398 to 385 | 676 to 662 | 0 | 5,006, 30 |
| `imt-do` (held out, 5,000 paths) | 13,652 to 13,583 | 96,226 to 93,113 | 0 | 3,079, 13,632 |

Against the Solidity written here (`make diff`): `sumUntil` 314 for
617, `firstOver` 350 for 696, `mixUntil` 707 for 1,310, `sumOdd` 411
for 728, each at its model's price on each call. None loses.

### Mutants

`make tamper-run` in `tests/do` (29 s, 1,416 MB, 1,474 MB): every
case is refused, and the Makefile now asks for these by name.

| Mutant | Where | Refused by |
|---|---|---|
| a REVERT in a turn said to carry other bytes | `SumUntilFactsTamper.lean` | `revertOk` |
| a REVERT in a turn on the path where its requirement holds | `SumUntilFactsTamper.lean` | `knowsOk` |
| a way out of a turn with another state than the turn leaves | `FirstOverFactsTamper.lean`, and the other three | `leaveOk` |

`FirstOverFactsTamper.lean` keeps the two of 2026-12-09 (a way out
where the turn goes on; the turn's end read without how the test
came out).

### What was run

Stopped or refused, first:

- `make lean` in `tests/do`, started without `LEAN_NUM_THREADS`: the
  watch killed it after 6 s, all together 13,258 MB (the largest
  process 1,202 MB), over the 12 GB. With three threads: 42 s, 2,225
  MB and 4,690 MB.
- `imt-do`'s first `regen`: `adder lean` refused it after 116 s
  (2,764 MB, 2,817 MB), "a turn does not leave on each way that sets
  the word that says done" (the message then): its stop is the number 0. Laid out since
  ("Not done", the first line), then 113 s, 1,345 MB and 1,402 MB.
- The first script that exported every graph failed in 10 s on its
  own `cd`; nothing was lost.

The rest, each under the watch, seconds, the largest process and all
together:

| Run | Result | s | MB | MB |
|---|---|---|---|---|
| `lake build` in `formal/` | builds | 42 | 2,016 | 2,091 |
| `make check`, two at a time | every test and example passes | 651 | 2,758 | 7,758 |
| `make rerun`, four at a time | every artifact is rebuilt byte for byte but the four loops', which differ from the commit before this one: "an artifact differs" names those 16 files and no other | 422 | 2,175 | 3,179 |
| every `Export` line of every `regen`, 120 graphs | each the text it was (`cmp`); the four loops' were compared with the text kept before the reader changed, and differ | 78 | 1,299 | 1,359 |
| `make heldout` | `draw`, `imt-do`, `rpow` and the two plain `sphincs` pass | 61 | 2,331 | 2,382 |
| `make test` | 45 and 13 tests pass | | | |

`make check` and `make rerun` ran before the last change to `src/`,
the stop that is 0. That change is one condition on a body with a
stop; after it the five loops of `tests/do`, its three `for`s, `rpow`
and `draw` were laid out again and every file is the same bytes, and
`make test` and `make heldout` ran with it.


### What the theorems do not say

As before: each is of the Lean function as written, on every call,
and says nothing of gas or of the Solidity it is measured against
(runs compare those). New here: nothing. The order the optimizer
gives a turn's requirements is untrusted like the rest of `src/`;
`Gen` checks the code it wrote against the kernel as exported.

### Not done

- A `for` that raises and never breaks still has a stop in its body,
  a node that is 0: `imt-do`'s levels. The optimizer lays out no
  way out for it (`emit_laid`), the two kernels carry the node, and
  the turn's end is checked where it is known zero. Its one user is
  held out; no kernel under `tests/` raises in a `for` with no
  `break` (`testing.md`, open).
- A kernel's own requirements are tested where their nodes are
  written (`testing.md`, open).
- A turn with several `break`s has one stop, a choice among their
  tests: `sumUntil` has two ways out, one a REVERT; two `break`s in
  one turn are in no artifact.
- The count stays: 34 a turn by the hand measure, what `rpow` loses
  to Solady. And the 68 bytes over the hand code.
- `FGraph::eval` and `to_text` know nothing of a body's requirements
  or stop.

## Step c, before it: measured by hand and designed, 2026-12-10

Nothing of the repository's code changed. The gate before step c
("The order toward the Tornado verifier"): `sortUnique` of
`tests/meaning` as code written by hand, its arrays in memory in
place, beside the baseline's function.

### The measure

Scratch, `/tmp/adder-dx/sort`: `gen.pl` writes the hand code, `asm.pl`
assembles it, `inputs.pl` and `draws.pl` the calls, `mid.pl` cuts a
call. The baseline's pieces are under `.context/heldout/sort/`
(`SortOnly.sol`, built as the verifier is: solc 0.8.36, via-IR, 500
runs, cancun) and the harness of `.context/heldout/stwo/verify/unit`.

**The hand code.** The function as written, called as
`sortUnique(uint256[])` (the count at 36, word i at 68 + 32 i, where
the function reads 0 and 32 + 32 i). `raw` lies at 0x80, `pos` after
it, at 0x80 + 32 n kept on the stack. Each loop counts its turns down
and has the optimizer's shape, 18 a turn; the sort's inner loop is the
function's `for` of `i` turns with its `break`, three JUMPI a shift;
each access computes its address from its index (SHL by 5, ADD of the
base) and carries nothing to the next. Two codes:

- `checked`: every read is `mload(lt(i, len) * addr)` and every write
  `mstore(x * addr, x * v)` with `x = lt(i, len)`: past the end a
  read finds word 0 of memory, kept zero, and a write puts 0 there.
  14 gas a read and 28 a write, no jump. It is `Kernel.lean`'s
  meaning on every index: `aget` is 0 past the end, `aset` nothing.
- `unchecked`: no test, where a fact gives the bound: a turn's
  counter under its count (`i < n`), `j ≤ i` in the sort, `u ≤ i`
  where the positions are kept (below).

**The baseline, in two cuts.**

- *The sort and the duplicates alone* (`SortOnly.sol`): the
  statements of `_sampleQueryPositions` from its insertion sort on,
  copied as they are; written here, a loop that copies the call's
  array where the source draws, and the count and the hash of the
  positions returned. Same calls, same answers as the hand code.
- *With the draws* (`Harness2.sampleQ`, the source's function behind
  an external one): the positions drawn from a digest. The raw
  positions it sorts were got from the harness's own draw
  (`chDrawU32sWord`), masked as the source masks them, and given to
  the codes above; `draws.pl` holds the count `sampleQ` returns to
  the distinct raw positions on every digest.

`evmrun diff`, the hand codes against `SortOnly`: all agree on 5,000
calls of 19, 22 or 31 words of 13, 16, 19 or 21 bits (the fixtures'
counts and sizes) and on 209 edge calls (no word, one, two, all equal,
in order, in reverse, 200 of up to 40 words of three bits).

| | `SortOnly` (solc) | by hand, `checked` | by hand, `unchecked` |
|---|---|---|---|
| bytes | 770 | 386 | 312 |
| mean, the 5,000 calls | 89,531 | 42,182 (0.471) | 31,085 (0.347) |
| mean, the 209 edge calls | 71,111 | 34,368 | 25,530 |
| dearer than `SortOnly` on (`each`) | | 0 calls | 0 calls |
| 19 words, a call (200 calls of 16 bits) | 59,771 | 28,393 | 20,921 |
| 22 words | 75,439 | 35,690 | 26,297 |
| 31 words | 132,578 | 62,102 | 45,769 |
| **19 words, the sort and the positions alone** | 56,301 | 26,461 (0.470) | 19,587 (0.348) |
| **22 words, the same** | 71,495 | 33,452 (0.468) | 24,754 (0.346) |
| **31 words, the same** | 127,211 | 58,945 (0.463) | 43,605 (0.343) |
| a shift of the sort (31 words in reverse less in order, over 465) | 380 | 166 | 122 |
| no word; one word | 1,022; 1,580 | 235; 598 | 235; 515 |

"Alone" is `evmrun stretches`, cut after the last CALLDATALOAD of
the copy and after the KECCAK256: the sort, the count, the positions
and the hash's 144 or more, without the copy in and the return. No
row loses. Where the gas goes at 19 words (`evmrun split`):

| | computing | copies needed | SWAP, POP, other copies | branches and loops | calls |
|---|---|---|---|---|---|
| `SortOnly` | 14,339 | 11,652 | 5,375 | 17,769 | 10,634 |
| `checked` | 9,465 | 8,586 | 3,730 | 6,611 | 0 |
| `unchecked` | 6,089 | 6,160 | 2,060 | 6,611 | 0 |

**With the draws**, 100 digests each, `evmrun call`:

| queries, bits | `sampleQ`, the whole call | `SortOnly`'s sort and positions on the same raw positions | the rest: draws, the harness's decoding and its array returned | `checked`, the same stretch | `unchecked` |
|---|---|---|---|---|---|
| 19, 16 | 64,474 | 56,685 | 7,789 | 26,635 | 19,717 |
| 22, 21 | 81,228 | 72,473 | 8,755 | 33,885 | 25,074 |
| 31, 13 | 142,163 | 130,244 | 11,919 | 60,278 | 44,588 |

The third column is two measures of two contracts and the fourth
their difference, not a cut of one run: the draws are interleaved
with the writes of `raw`, and no opcode marks where they end. The
hand code has no draw; a loop until enough are drawn is step c's
other half and is not measured here.

**The figures 24,320 and 51,209 are not the function's cost.** They
are what `tools/prof` gives the function's own lines inside `verify`
(13,982 instructions at 31 queries, `log/verify-wf-log8base.prof`).
The function called by itself is 64,474 at 19 queries and 142,163 at
31: solc's checks of an index and of a subtraction are code of no
source line, counted in `verify` as code outside a function (135,882
there). The comparison above is of the function, not of the lines.

**The first loop as one copy.** `unchecked` with its first loop a
`CALLDATACOPY` (288 B): 19,709, 24,896 and 43,801 a call at 19, 22
and 31 words, 1,212 to 1,968 less; 29,558 over the 5,000. `checked`
so: 39,863.

### What the gate says

- **Code by hand beats the baseline's function on the stretch it
  shares**, at each size, on every call: 0.35 of it with no test of
  an index and 0.47 with one at every access. The array's place, a
  stretch of memory at a base with entries of a word, is kept.
- **The tests of an index are 26% of the checked stretch**: 6,874 of
  26,461 at 19 words, 8,698 of 33,452 at 22, 15,340 of 58,945 at 31;
  35% over the code without them. 44 of a shift's 166. The checked
  code is built first (it needs no fact and already beats the
  baseline), the facts after it, for a quarter.
- Where the baseline spends: 380 a shift for 122. Its jumps and
  calls are 28,403 of 59,771 at 19 words (each index goes through a
  check in a function of its own), where the hand code's jumps are
  6,611.

What the hand code leaves out, each an estimate and none measured:
the tool makes the inner loop a function (a call there and back an
outer turn, about 30 gas, 540 at 19 words); a region's size must be
bounded for its addresses not to wrap (one test of `n`, about 22
gas, once: "One machine", 3); `checked` rests on word 0 of memory
being zero, which is free where the checker knows memory nothing
wrote (5 gas where it must be stored).

### One machine for regions

Three things lie in memory as stretches and not as words written one
at a time: an array of a length the call gives, the call's data
copied once, and the bytes of a hash's input that no turn changes
(`layout.md`, transformation c). Today the checker's memory is a list
of writes at literal places, walked at each read, and a loop's head
keeps of it only literals. One machine takes the three: **a region is
one entry of that list**, known by what it holds, not by a write for
each word.

1. **A region.** A new `Place`, `region (base cap lo : Nat)`: `cap`
   words from the address that node `base` is, which is at least the
   literal `lo`. Its reach for an old read is `Reach.above lo`, as
   `Place.past`'s: a read or a write at a literal place below `lo`
   passes it by, and anything else is refused, so no rule there is
   today learns of regions and none is weakened. Its `Seg`'s tag says
   what it holds, three new `Tag`s:
   - `arr (a n : Nat)`: word i is entry i of the array node `a` for
     each i below the array's length, which is exactly node `n`;
     from there to `cap`, anything.
   - `data (off : Nat)`: byte k is byte `off + k` of the call's data,
     `off` a node.
   - `fresh`: nothing was written from `base` on. A run starts with
     memory of zeros (`Runs`, `Evm.lean`), so the first state has
     one `fresh` region from the layout's top, and a new array of
     zeros costs no store.
2. **An address.** Two new `Tag`s for a value on the stack:
   `entry (b i : Nat)`, exactly node `b` plus 32 times node `i`, a
   word; and `guarded (b i n : Nat)`, that where node `i` is below
   node `n` and 0 elsewhere. `cslot`'s shape: SHL by 5 of an exact
   node, ADD of the base; then MUL by the tag of `lt i n`.
3. **A fact.** `le (x c y)`: node `x` plus the literal `c` is at
   most node `y`, `x` or `y` possibly a literal. A segment is checked
   *given* a list of them, as a read is given a bit's value today
   (`Given`, `wordTag`'s `asm`): the state does not carry them, and
   the rule that joins the segment owes each. Four places owe them:
   a test passed (`lt a b` known not zero is `a + 1 ≤ b`: `knowsOk`'s
   list); a turn's counter (`r ≥ 1` and `r ≤ count`, so the index
   `count - r` is below the count); a loop's own, stated at its head
   and owed at its entry and at each way round (`j ≤ i`; `u ≤ i`);
   and a node's bound (`Tag.val`). They close under `x + c ≤ y ≤ z`
   and under a node that is `add x (num c)` with no wrap. A region's
   `cap` has a literal bound among them, so that `base + 32 * cap`
   is a word: an array of a length the call gives asks the function
   for a test of that length.
4. **Past the length and under the capacity.** A write without a
   test asks only `i < cap`: where `i` is past the array's length
   the array does not change (`aset`) and the word written is one of
   those the region promises nothing of. A read without a test asks
   `i < n`. So the positions kept at `u ≤ i` need no fact about how
   many are new: the region of `pos` is given `n` words, and `u ≤ i
   < n` is two facts of the shape above. The capacity is the
   optimizer's to choose, at or above the length.

What each of the three is in it:

| | The region | Made by | Read by | Kept round a loop, through a call |
|---|---|---|---|---|
| an array | `arr a n` at a base the code computes | `anew` out of `fresh`; a function's argument | `aget` at `entry` or `guarded`; a hash of `Part.arr` | at the head `arr (avar j)`, at the way round the body's next array, at the end the loop's `.arr j`; a body that does not name it keeps it as it is |
| calldata copied once | `data off` at a literal base | one CALLDATACOPY of any length (32 bytes at most today) | MLOAD at a literal offset inside: the `word` tag that CALLDATALOAD gives; a hash of `Part.data` | says the same in every view: kept as literals are |
| a hash's bytes that no turn changes | the writes there are today, at literal places below every region | as today | as today (`hashOk`'s cuts) | kept where each tag says the same a turn later (`memKept`, literals alone today): a node the body does not compute |

The second and third need no fact and no address tag; the first
needs all four pieces. That is the order of the split below, with
the array first because the gate is its.

### The rules, each with its mutant and two users

Every rule is `Check.lean`'s and needs two unrelated users; none
exists yet. Users: **S** `sortUnique` and **L** the Merkle `layer`,
kernels of `tests/meaning` to be built under a new `tests/array`;
**B** `batchInv` (two loops, read forward and written backward); **Q**
the held-out queries; **X** `examples/sphincs`' siblings and **V**
the held-out `verifyTraceFromCalldata` for calldata.

| Rule | Says | Mutant refused | Users |
|---|---|---|---|
| `cnew` | a `fresh` region cut in two: `arr (anew n 0) n` of `cap` words at its base, `fresh` from its end; `cap` bounded, `n ≤ cap` | a second array whose base is a word short of the first's end | S, B, L |
| `cidx`, `cguard` | SHL by 5 and ADD of a base is `entry b i`; MUL by `lt i n` is `guarded b i n` | a shift of 4; the guard on another array's length | S, B, L |
| `cat` | MLOAD at `entry b i`, given `i + 1 ≤ n`, is `aget a i`; at `guarded b i n` with word 0 a literal 0, the same with no fact | the read with its fact taken away; a read of the array as it was before a write | S, B, L |
| `cput` | MSTORE at `entry b i`, given `i + 1 ≤ cap`, makes the region `arr (aset a i v) n`; guarded, with the value guarded too | a write bounded by another region's capacity; a guarded write whose value is not guarded | S, B, L |
| `arrStep`, `arrEnter`, `arrLeave` (`Loop.lean`) | a loop whose state has arrays: the head's regions are `arr (avar j)`, a way round leaves the body's next arrays, the exit the loop's results; with `loop_leaves` too | a way round with the array of the turn before; an exit that names the other array | S, B, L |
| `factsOk` | the facts a segment is given are owed: by a test, the counter, the loop's own at entry and round, a bound | a loop's fact that a turn breaks (`u` raised by two under `u ≤ i`); a counter's fact outside its turn | S, Q, B |
| `chash` | KECCAK256 from `entry b s` over `32 * c` bytes, given `s + c ≤ n`, is the hash of `Part.arr a s c 32` | a count one more than the fact gives | S, L |
| `ccopy` | CALLDATACOPY of a length that is a node, to a `fresh` or a literal place, makes a `data` region; MLOAD inside is the calldata word | an MLOAD 32 off; a read after a write into the region | X, V |
| kept at a head (`memKept` wider) | a write whose tag is a node no turn computes is kept round a loop that stops and through a call | a body that writes a byte of it | X, the draw |
| a region through a call (`Call.lean`) | a function given an array reads and writes it at the base it is given (`Tag.base`'s way), and its caller finds the result there | a callee that writes past the capacity it was given | L, Q |

The upper check gains what each asks of the two kernels:
`Refine.lean`'s facts for array nodes (an `aget` of the kernel of
words is the source's, a body's arrays as its words are today), and
one rule of its own, **a copy read as a loop**: the source's loop
that sets entry i to the calldata word at `off + 32 i` is the kernel
of words' array of that data. It is what turns the first loop into
one CALLDATACOPY (1,212 to 1,968 above) and it is transformation c
said of an array; its node is new in `Kernel.lean`, which nobody
reads.

**Not in the machine:** an array that grows (`apush`) past its
capacity, an array of arrays, an entry narrower than a word, and
memory given back. Regions are cut from `fresh` and never joined.

### The split

Step b's way: the risk first, with no proof; then the proof; then
what the proof does not need to be right.

| | What | Closes | Ends when |
|---|---|---|---|
| c-1 | `src/` alone, and a probe. The graph text and the kernel of words take array nodes; the optimizer lays out `sortUniqueKernel` (exported from `tests/meaning`, with a test of `n`) with a region for each array and every access `guarded`; no fact, no proof, `formal/` untouched. In scratch, `Check.lean` copied with `Place.region` and `cat`, and one `decide +kernel` of the sort's inner turn timed | the gas (does the optimizer reach the hand code) and the check's time (assumption 1 of `../archive/stark-verifier.md`: a stretch at a loop's cost, not a write's) | the code agrees with `SortOnly` on the calls above, within a tenth of `checked` by hand: 31,232 or less at 19 words, 68,312 at 31, 183 a shift; every artifact the same bytes; the scratch turn checks in the time of a turn of `tests/do` or the list of writes is designed again before c-2 |
| c-2 | The machine: `cnew`, `cidx`, `cguard`, `cat`, `cput`, `chash`, the three loop rules, `Refine`, `Gen`, the mutants. Guarded accesses only. `tests/array`: S, B and L, each a kernel of `Kernel.lean` written by hand, its theorem stated of that kernel (the test's `Statements.lean` says that `Kernel.lean` is read there) | the proof of an array round a loop, the hardest part and the one the rest stands on | the three are built and proved (`propext`, `Quot.sound`), their mutants refused, `make check` passes, every other artifact the same bytes; no line of a trusted file |
| c-3 | Facts, and the accesses with no test; the reader takes Lean's `Array Nat` in a `for`'s state, so `Plain.lean`'s lines go in here, **if approved**; a loop until enough are drawn. Held out: the queries (drawn, sorted, duplicates dropped) and the two `batchInv`, with their theorems of the functions | the quarter the tests cost; the theorem's right-hand side a function | the queries within a tenth of `unchecked` by hand on the sort's stretch (21,546 at 19, 47,966 at 31) and compared with `sampleQ` whole, `batchInv` with the baseline's two, losing rows beside winning ones; `factsOk`'s mutants refused; `tests/array`'s three read from functions |
| c-4 | Calldata copied once and a hash's fixed bytes: `ccopy`, the copy read as a loop, `memKept` wider | row 5 of `layout.md`, in the same machine | `examples/sphincs`' siblings and the held-out trace's paths use it, none dearer on any path; S's first loop is one CALLDATACOPY |

An array through a call is not in c: it is the step after ("After
the arrays", 1), and L in c-2 is the layer's turn alone, its arrays
the loop's.

Lines, estimated; the second figure doubles the first, and step b
came to the doubled figure (2,608 added under `formal/` for 1,500
to 2,500). The 900 to 1,400 of `../archive/stark-verifier.md`'s stage 4 was
counted before the reader and the facts were in it and is too low.

| File | What | Lines | Doubled | In |
|---|---|---|---|---|
| `src/graph.rs`, `words.rs`, `lower.rs` | array nodes read, shared, lowered, written back | 350 to 550 | 700 to 1,100 | c-1 |
| `src/codegen/` | a region for each array, the accesses, their price in the model | 400 to 650 | 800 to 1,300 | c-1, c-3 |
| `Check.lean` | the place, five tags, `cnew` to `chash`, `ccopy` | 150 to 220 | 300 to 440 | c-2, c-4 |
| `Sound.lean`, `Frame.lean` | what tagged memory promises of a region; each rule sound | 500 to 800 | 1,000 to 1,600 | c-2 |
| `Loop.lean` | arrays in a loop's state, with a turn that leaves | 300 to 500 | 600 to 1,000 | c-2 |
| `KernelProps.lean` | lemmas of the array nodes; a body with arrays (today words alone) | 200 to 350 | 400 to 700 | c-2 |
| `Refine.lean` | array nodes and bodies with arrays; the copy read as a loop | 250 to 400 | 500 to 800 | c-2, c-4 |
| `Gen.lean`, `Export.lean` | the text, regions in a state, the facts given, the mutants | 400 to 600 | 800 to 1,200 | c-2, c-3 |
| a new `Facts.lean` | `le`, its closure, the four that owe | 200 to 350 | 400 to 700 | c-3 |
| `Expr.lean`, `Do.lean`, `Read.lean` | an array in a `Prog`'s and a `for`'s state | 500 to 900 | 1,000 to 1,800 | c-3 |
| `tests/array`, held out | sources, statements, baselines | 300 to 500 | 600 to 1,000 | c-2, c-3 |
| `Plain.lean`, **trusted** | below | 9 | | c-3 |

In all 3,550 to 5,820, 7,100 to 11,640 doubled: c-1 about a fifth,
c-2 half, c-3 a quarter, c-4 the rest.

### What is asked of the trusted files

**`Lang.lean`: no line.** The arrays' meaning is `Kernel.lean`'s
(`anew`, `aset`, `aget`, `alen`, `Part.arr`), there since step 1a
and read by nobody.

**`Evm.lean`: no line.** MLOAD and MSTORE are modelled at any
offset, KECCAK256 over any stretch, CALLDATACOPY (`cdcopy`,
`copyData`) of any length, and a run starts with memory of zeros.
MCOPY is not modelled and is not asked for: nothing above copies
memory to memory.

**`Check.lean`** is not trusted but is not to be weakened: every rule
above is added, with its mutant, and `Place.region`'s reach for the
rules there are is `above`, which they have.

**`Plain.lean`: nothing is needed, and nine lines are proposed.** A
function writes an array with Lean's own `Array Nat`:
`Array.replicate n v`, `a[i]!`, `a.set! i v`, `a.size`. They are
Lean's as `for` and `if` are, and they mean what `Kernel.lean` says
(0 past the end, nothing past the end): scratch
`/tmp/adder-dx/sort/Arr.lean` checks it. What is proposed is a name
for the one thing a function would else spell out, the bytes a hash
takes of an array, and the sentence that says which of Lean's
operations a function may use. Not edited; to be approved or
refused:

```lean
-- in the header, after "... and hash bytes (`keccakBytes`).":
An array of words is Lean's own `Array Nat`: `Array.replicate n v`,
`a[i]!` (0 past its end), `a.set! i v` (nothing past its end) and
`a.size`; `arrBytes` is what a hash takes of one.

-- after `keccakBytes`:
/-- Entries `start` to `start + count` of an array as bytes, each its
    last `width`, one entry's after another's: those there are, where
    the array is shorter. What `keccakBytes` takes of an array. -/
def arrBytes (a : Array Nat) (start count width : Nat) : List Nat :=
  ((a.toList.drop start).take count).flatMap (lowBytes width)
```

Three lines of comment in the header, three of doc, two of
definition and a blank. `Kernel.partBytes` of `Part.arr` is
`arrBytes` of the array by `rfl` (the scratch file; no axiom). With
it `sortUnique` ends `keccakBytes cd (arrBytes pos 0 nUnique 32)`.
**Refused, the cost is the reader's alone**: it matches
`(a.toList.drop s).take c |>.flatMap (lowBytes w)` as a shape, and a
function may write that shape in several ways.

### What was run, and what is not known

No run was killed and none came near a limit. The two Lean runs
under the watch: the scratch file, first with two errors of mine in
it (3 s, the largest process 394 MB, all together 449 MB), then
passing (under a second). `forge build` of `SortOnly.sol`, 0.1 s.
Everything else is `evmrun`.

- The hand code is no proof and no artifact: nothing checks that it
  computes `sortUnique` but the calls compared.
- The time of a check over a region is not measured: c-1's probe.
- `j ≤ i` has to pass into the function the inner loop becomes: a
  fact at a function's entry, owed at each call. In the table under
  `factsOk`; not designed further.
- The draw (a loop until enough are drawn, eight a hash) and
  `batchInv` were not written by hand.

## Step c-1: the optimizer lays out arrays, every access tested, 2026-12-10

`src/` and `evmrun` alone: no line of `formal/`, no theorem. The
scratch is `/tmp/adder-dx/c1`.

### What is built

- **The text** (`graph.rs`). Array nodes as `Kernel.lean` has them:
  `anew n v`, `aset a i v`, `aite c x y`, `aget a i`, `alen a`, `AV j`
  for a body's array, `harr a start count width` for a hash of
  entries, `XL body count kind j init... | ainit...` for a loop whose
  state has arrays (`kind` `r`, `w` or `a`: a residue, a word, an
  array of what it ends in), `xcall` the same for a call, and a
  body's line `AN` for the arrays it leaves. `alit`, `amk` and
  `apush` are not read.
- **Arrays into memory** (`arrays.rs`, new). After the shared copy is
  made, `flatten` rewrites every array node into words and four
  operations on memory (`mload`, `mstore`, `base`, `hashmem`), and
  the rest of the optimizer sees words alone. An array is its base
  address, a word. A store leaves the base under a new name, at no
  instruction, so that what reads the array afterwards comes after
  it. A body takes each array's base as one more word of its state
  after its own, and its length as another unless it keeps that
  length as a word no turn changes.
- **Every access is tested.** A read is `mload(lt(i, n) * (base + 32
  i))`, a write `mstore(g * address, g * v)` with `g` the same test:
  past the end a read finds word 0 and a write puts 0 there.
  `aite c (aset a i v) a` is one store whose test is `c` and the
  index's together.
- **Where a region lies.** The first array's base is past the code's
  own memory, found by laying the kernel out twice; a second array's
  is the first's end, `base + 32 n`. `anew` is taken with entries of
  0 alone (memory nothing wrote), and its length must be under a
  requirement of the kernel, `n < c` with `c` at most 2^32, so that
  no address wraps: a kernel without one is refused.
- **Word 0 stays zero.** Nothing is kept at address 0 before the
  return, and a kernel with arrays that also hashes words is refused
  (the words of such a hash are stored from 0 on).
- **An array is written in place**: a read of an array after an entry
  of it is set, or after a loop or a call that writes it, is refused
  (`arrays.rs`'s `taken`). No copy is made.
- **The model** (`<name>.gas`). Two new lines: `grows`, memory is as
  long as a call says and its cost is not one figure; `hash
  <offset>`, a KECCAK256 over an array, counted at 30 whatever words
  it takes. `evmrun` reads both (`Model`), the one change outside
  `src/`; every other comparison is as before.
- Rust tests: six of `flatten` and two of the layout.

**Provisional:** the kernel of words and the facts `adder lean`
writes for a kernel with arrays say `mload`, `mstore`, `base` and
`hashmem`, which `Gen` does not read. c-2 decides what they say: the
design keeps the kernel of words at the level of arrays (`aget`,
`aset`), with an address a tag and not a node.

### Gate 1: the sort, laid out

`sortUniqueKernel` of `tests/meaning`, exported in scratch
(`SortGraph.lean`, `lake env lean` in `tests/meaning/formal`), with
three changes the layout asks, none for gas: the two lengths under a
requirement (`n < 2^32`, the count of positions the same); the inner
loop in a function of its own, a loop in a loop's body; the inner
turn's stop written `ite cond 0 1`, where the kernel has `iszero
cond` (below). Held to `sortUniqueCall` on the test's calls
(`#guard agree`). `adder lean`: 32 s, 37 MB.

`evmrun diff` against `SortOnly`, `each`: the 5,000 calls and the 209
edge calls all agree, none dearer than the baseline, each at its
model's price. `evmrun cost` on those and one call that reverts
(`n` = 2^32): the model agrees, 1,336,932 turns of 5 loops. The
second requirement's revert no call reaches.

| | `SortOnly` (solc) | by hand, `checked` | the optimizer | of `checked` |
|---|---|---|---|---|
| bytes | 770 | 386 | **577** | 1.49 |
| mean, the 5,000 calls | 89,531 | 42,182 | 42,579 | 1.009 |
| mean, the 209 edge calls | 71,111 | 34,368 | 35,448 | 1.031 |
| 19 words, a call (bar 31,232) | 59,771 | 28,393 | 28,972 | 1.020 |
| 22 words | 75,439 | 35,690 | 36,207 | 1.014 |
| 31 words (bar 68,312) | 132,578 | 62,102 | 62,214 | 1.002 |
| 19 words, the sort and the positions alone | 56,301 | 26,461 | 27,006 | 1.021 |
| 22 words, the same | 71,495 | 33,452 | 33,934 | 1.014 |
| 31 words, the same | 127,211 | 58,945 | 59,022 | 1.001 |
| a shift of the sort (bar 183) | 380 | 166 | 154 | 0.93 |
| 31 words in order, a call | | 22,686 | **25,028** | 1.10 |
| no word; one word | 1,022; 1,580 | 235; 598 | **364; 810** | 1.55; 1.35 |

The three bars are met. Against the hand code the optimizer's code
loses on its size, on a call of no or one word, and on what an outer
turn costs apart from its shifts (31 words in order: 2,342 more, 75
a turn); it wins a shift by 12, and the two meet near 31 words.
Commands: `evmrun diff ... in:<file> each`; `evmrun gas` on lines 1,
2, 7 and 8 of `edge.txt`; `mid.pl` (`evmrun stretches`, cut after
the copy's last CALLDATALOAD, the 21st at 19 words, and after the
KECCAK256); `evmrun split` at 19 words: computing 10,242, copies
needed 9,281, SWAP and POP 4,412, branches and loops 4,602, calls
432 (by hand 9,465, 8,586, 3,730, 6,611, 0).

Seen in the code and not acted on:

- The inner loop is a function: a call there and back each outer
  turn, and its state passed: most of the 75, by estimate.
- The store under a choice leaves a copy of its address on the stack
  that the next instruction but one drops (DUP3, POP: 5 a shift).
- `n` is read from the call's data four times.

### Gate 2: a region in `decide +kernel`

Scratch (`probe/gen.pl`): `Check.lean`'s lines up to `lastOk` copied,
with `Place.region`, five tags (`addr`, `off`, `entry`, `guarded`,
`arr`) and one rule `carr` (SHL by 5 of an index, ADD of the base,
MUL by the guard, MLOAD, MSTORE) tried before `cexec`. The segment is
the inner turn's own bytes as laid out above, offsets 471 to 512: 39
instructions, one tested read, one store under a choice, a kernel of
17 nodes at the level of arrays, a witness of 12, the table and the
graph as trie literals. `LEAN_NUM_THREADS=3 /usr/bin/time -l lake env
lean`, in `formal/`:

| | real | process peak |
|---|---|---|
| the file without the theorem | 0.68 s | 482 MB |
| `segOk ... = true := by decide +kernel`, memory of two regions and word 0 | 0.72 s | 500 MB |
| the same with 16 other words written | 0.73 s | 503 MB |
| with 64 | 0.76 s | 513 MB |
| for reference, `tests/do`'s `LargestArtifact.lean` whole, 24 `decide` | 0.90 s | 1,454 MB |

A segment through a region costs 0.04 s and 18 MB over the file, as
a segment of words does; a tampered end state (the region left
holding the `aset` and not the `aite`) is refused. No bottleneck:
the list of writes is kept. A region is one entry that a store
replaces where it lies, so the list does not grow with the stores,
and 64 other writes add 0.04 s to the segment.

What the probe says to c-2:

- At the level of arrays a base is no node: the stack's word is a
  tag of the region (`addr id`), and a loop's head and a function's
  entry carry it as they carry `exact k`.
- A store under a choice needs its test to be 0 or 1, and `isBit`
  knows an AND only with the number 1: the AND of two comparisons
  must be known as a bit.
- A read whose guard has a test besides the index's is refused: 0
  is not the entry.
- The rule for SHL takes the index's node from the witness, and must
  not take a SHL of two literals from `cexec`.

### Found on the way

- **A stop written `iszero cond` is not laid out**: `sign` knows a
  turn's way out where the stop is a test, a number or a choice of
  numbers on a test. The kernel of `tests/meaning` writes the first.
  Open, for c-2: `sign` learns ISZERO of a test, held to every
  artifact's bytes.
- **A turn that leaves must have computed what it leaves before the
  jump**: the store under a choice is laid at the `aset` when its
  test is computed by then, not at the `aite`.

### Not done, and what no proof covers

Nothing here is proved: the code is held to the baseline by 5,209
runs and to its model by `evmrun cost`, and `Gen` reads no array.
Unbuilt: an access without a test, `apush`, `alit`, `amk`, an array
with entries that are not 0 at first, a hash of part of an array, a
kernel with arrays and a hash of words, an array read after it is
written. Regression: `make test` (53 of `adder`'s pass); `make rerun
DIRS="tests/hash tests/control examples/math examples/calldata"`,
every artifact byte for byte (214 s, peak 1,185 MB, group 1,254 MB).
The whole `make rerun` and `make check` wait for c-2's end.

## Step c-2, first part: regions in the checker, proved, 2026-12-10

What was asked of c-2 was the rules for tested accesses with their
soundness, the generator, the upper check, the optimizer's formats and
`tests/array` with three kernels. What is built is the first of
these: the lower check for regions and its soundness, joined by hand
into two theorems about bytecode. `Gen`, `Refine.lean`, `Export.lean`
and `src/` read no array yet, and `tests/array` does not exist. The
trusted files are unchanged, and no rule that was in `Check.lean` is.

### What is built

| file | what | lines |
|---|---|---|
| `Check.lean` | `Place.region j lo`; tags `addr`, `len`, `off`, `size`, `entry`, `inside`, `guarded`, `masked`, `arr`; `isBit` knows an AND of two tests; `carr`, `astep`, `arun` and the checks over them | +306 |
| `Kernel.lean` | `Env.base`, `Env.cap`: where a region lies, read by no node | +10 |
| `Sound.lean`, `Frame.lean`, `KernelProps.lean`, `Refine.lean`, `Call.lean`, `Bridge.lean`, `Gen.lean` | the cases of the new tags and the place, array lemmas, an `Env` written by field | +118, +94, +87, +9, 12, 2, 22 |
| `Region.lean` (new) | `Fit`, `RegsOk`, `AState`; each rule of `carr` sound; `aseg_to`, `afork_to`, `aforkVal_to`, `alast_sound`, `alast_asked`, `arevert_sound`; `zero_ok`, `new_ok`; `view_ok` | 1,414 |
| `ArrLoop.lean` (new) | `state_view`; a loop whose state has arrays (`astepOk`, `aleaveOk`, `aentryOk`, `aexitOk`, `aloop_leaves`); a function laid where it is called (`aenterOk`, `abackOk`); `laid` | 876 |
| `RegionTest.lean` (new) | two codes written by hand with their theorems, five codes and seven states refused | 274 |

### The design, as built

- **Where a region lies is in `Env`, and no node reads it.** `base j`
  and `cap j` are fields with defaults; `evalNode` ignores them
  (`den_regs`), so a kernel means what it meant. The lower check says
  of the code's memory what the upper check never sees.
- **A second universe of steps.** `astep` is `cstep`, and `carr`
  where `cstep` fails. A check without regions is `crun` as before:
  no artifact's proof changes but for how `Gen` writes an `Env`.
- **The invariant is `StateOk` and `RegsOk`.** `RegsOk` says: region
  `j` holds its array's entries as words (`holds`), the regions lie
  one after another from `lo ≥ 32` on and end below `2^64 (j + 1)`
  (`fit`), and nothing is written past what the state remembers
  (`fresh`). `regionAt` finds a region's latest write past writes at
  literal offsets below `lo`, known or no longer.
- **An access is tested, and the test is in the address.** LT of an
  index and a length gives `inside x a`; SHL by 5 and ADD of the
  start give `entry j x`; their product is `guarded`. A read at a
  guarded address is the `aget`: past the end it reads word 0, which
  the state must know to be the literal 0. A write stores a `masked`
  word at a guarded address: past the end it stores 0 at 0.
- **One lemma for every change of view.** `stateView rel arrs head
  back` holds slot by slot and write by write; `state_view` carries
  `AState` across any two kernels whose regions lie the same. A
  loop's step, its leaving, its entry, its exit, a function's entry
  and its return are six uses of it.
- **A loop.** `aloop_leaves` is `loop_leaves` with `St` for the
  list of words and `turns` of `Kernel.lean`. A length is a slot of
  the stack tagged `len a`; the head carries it as it carries the
  count.

### Decided differently from what was asked: to be confirmed

- **A function over arrays is laid where it is called.** The rules
  are changes of view (`aenterOk`, `abackOk`), the function asks
  nothing, and its regions are its one caller's. `Call.lean`'s rules
  for a real CALL do not carry a region. c-1's code for the sort
  makes a real call (`FN 2 462 4 2`), so one of the two moves: the
  optimizer lays such a function in place, or `Call.lean` learns
  regions (a frame for what the callee may write, about the size of
  `Region.lean` again).
- **`anew` only in the kernel a call runs**, its length a node below
  `2^32` by a hypothesis of `new_ok` that a requirement must give.
- **No choice of ways over a state with arrays** (`awaysOk` was
  written and removed: it had no soundness).

### `RegionTest.lean`: what is held, and what is refused

`lake build Adder.RegionTest`, 1 s after the library, peak 555 MB;
both theorems on `propext` and `Quot.sound`.

| theorem | code | says |
|---|---|---|
| `run` | 44 bytes: a tested write and a tested read of four zeros | `Returns cd bytes [nth (setAt (replicate 4 0) (cd 0) (cd 32)) (cd 64)]` |
| `fillRun` | 91 bytes: a loop of `cd 0` turns, each a tested write, then a tested read | `Returns cd fillBytes [den ... fillNodes 8]`, the loop being `turns` |

| rule | taken by | refused |
|---|---|---|
| `zeroOk` | `run`, `fillRun` | memory written to |
| `newOk` | `run`, `fillRun` | a region below offset 32; region 1 with no region 0 |
| `carr` LT (`inside`) | `run` twice, `fillRun` twice | `long`: a test against 5 where the length is 4 |
| `carr` SHL, ADD (`off`, `entry`) | `run`, `fillRun` | `astray`: an address from offset 160 |
| `carr` MUL (`guarded`) | `run`, `fillRun` | `crossed`: the test of another index |
| `carr` MUL (`masked`), MSTORE | `run`, `fillRun` | `loud`: a word no test multiplies |
| `carr` MLOAD | `run`, `fillRun` | `bare`: an address no test multiplies |
| `aentryOk` | `fillRun` | a length that is the count's word |
| `aforkOk`, `astepOk` | `fillRun` | a region left as it was; a count not one less |
| `aexitOk` | `fillRun` | a region said to hold the array before the loop |

Each refused code is held at the instruction (`refusedAt`: every
step before it passed). The two users of each rule are two codes
written here, not two unrelated kernels: the rule of two users is
not met until `tests/array` exists. Proved and taken by nothing:
`ctest` (an AND of a test and a bit), the store under a choice
(`setIs` with a test), the start of the next region (`size`), the
hash of a region, `aforkValOk`, `arevertOk`, `alast_asked`,
`aleaveOk`, `aenterOk`, `abackOk`.

Found by the test: the hash of a region takes its size from a slot
tagged `len`, which a loop's head or a function's entry gives; of an
array just made, whose length is a literal, there is no rule.

### What the theorems do not say

`run` and `fillRun` are about two codes written by hand; no code of
the optimizer has passed `carr`. `fillRun` states the kernel's
`den`, which is not unfolded to a function. Nothing is said of gas.
That revm's memory is the model's for these codes was not run.

### Not done

- `Gen`: no plan, witness or proof for a kernel with arrays.
- The upper check: `Refine.lean`'s `StateRel`, `EnvRel` and
  `LoopsRel` are over lists of words. Either they learn arrays, or a
  kernel with arrays is checked against itself (the low kernel is
  the source's, nothing shared), which leaves the optimizer no
  rewriting across an array.
- `src/`: `arrays.rs` flattens to MLOAD and MSTORE before the `.ir`
  is written, so the `.ir`, the witness and the plan are at the
  level of words in memory, not of arrays; a length is not always a
  slot; a kernel that keeps an array and hashes words is refused
  (the Merkle layer). `sign`'s ISZERO of a test is not fixed.
- `tests/array`: none of `sortUnique`, `layer`, `batchInv`.

### What was run

All under the watch (8 GB a process, 12 GB together),
`LEAN_NUM_THREADS=3`; none was killed.

| command | result | time | process peak | group peak |
|---|---|---|---|---|
| `make lean` | built | 32 s | 1,871 MB | 1,930 MB |
| `make -C tests/control proofs` | three generated files differ in how an `Env` is written | 19 s | 1,392 MB | 1,454 MB |
| `make -C examples/sphincs proofs` | one generated file, the same | 8 s | 2,179 MB | 2,241 MB |
| `make check` (2 at a time) | 17 directories pass, 53 tests of `adder` | 582 s | 2,891 MB | 8,763 MB |
| `make rerun` (4 at a time) | every artifact byte for byte | 386 s | 2,098 MB | 2,933 MB |
| `make heldout` | passes | 159 s | 2,809 MB | 2,861 MB |

`src/` is as c-1 left it. `Lang.lean`, `Plain.lean` and `Evm.lean`
are unchanged.

## Step c-2, second part: the optimizer's arrays proved, 2026-12-10

Decided after the first part: a function over arrays is laid where it
is called (`aenterOk`, `abackOk`; a real CALL with a region's frame
waits for the Merkle paths), and the upper check of a kernel with
arrays is that the nodes the lower check ran against are the
kernel's own (`Refine.lean` learns no arrays here). `Lang.lean`,
`Plain.lean` and `Evm.lean` are unchanged, and no rule of
`Check.lean` that was there is weaker.

### What is built

- `src/`: `arrays.rs` says of each node it makes what it is in the
  kernel (`Why`: the test of an index, 32 times an index or a length,
  a word under a test, a read, a store, a hash), `words.rs` writes
  those as lines `A <unit> <position> <kind> ..` of the facts with
  the kernel's own node numbers, and `structured.rs` starts the plan
  with `REGIONS <offset>`. Every length is a word of a body's state
  after its bases, and the length a body leaves is the length of the
  array it leaves in that place, so that the checker reads it of that
  array.
- **An array and a hash of words in one kernel**: where a kernel
  keeps arrays, a hash of words stores and hashes from offset 32, one
  gas more for each hash, and the code's own memory is counted from
  there. Word 0 stays the 0 a read past an array's end finds.
- **A stop written `iszero c`**: `sign` (`structured.rs`) and
  `signOf` (`Loop.lean`, with its proof) know the ISZERO of a node
  whose sign is known, and a stop nothing else reads is not computed.
  The sort with its stop written so is byte for byte the code of the
  stop written `ite c 0 1`.
- `Export.lean`: `exportArrays` writes a kernel of `Kernel.lean`
  with arrays as graph text.
- `GenArr.lean`: from the kernel, the code, the facts' `A` lines and
  the plan, the artifact file. It follows the plan with the rules of
  `Region.lean` and `ArrLoop.lean` against the kernel's own nodes,
  then states `K.nodes = lowNodes` (and the bodies, outputs and
  requirements) by `decide +kernel` and the final theorem
  `Runs cd code (K.outcome cd)`. With `tamper`, the same run keeps
  mutants (below).
- `tests/array`: four kernels with their theorems, mutants, Solidity
  baselines written here, `diff` and `cost`.

### Added to the checker, each proved

- **What lies under a loop is kept as under a function.** A slot
  under a loop's state is tagged `kept p` in the body, position `p`
  of the stack at the loop's entry (`enterTags` in `aentryOk`), and
  takes back the tag it had there at the exit (`backTags` in
  `aexitOk`). Before, a slot under a loop lost all that was known of
  it.
- **The end of a turn read on the path that came there**
  (`aread_under`, with `readOk`), and the two sides of a branch
  joined (`achooseOk`, `achoose_to`): `chooseOk` and the same memory.
- **A length said of an array made as long as another**: `lenIs`
  takes `len b` for an array made by `anew n _` where `n` is
  `alen b'` and `b'` is as long as `b`.
- Two tags, `any` (a word of which nothing is said) and `kept i`;
  `isBit` knows the OR of two tests.
- Removed: `awaysOk` and `arefused`, which nothing used and no
  theorem was about.

### What a kernel must be for this check

The upper check is an identity, so the optimizer rewrites nothing
across the kernel's nodes and the kernel is written as the lower
check can follow it:

- no two nodes that are structurally the same, a number apart (the
  optimizer's graph holds each once);
- an array a loop or a function takes is read afterwards as what
  that loop or function leaves (`(.arr i)` of the same node);
- a hash of all of an array counts its entries with `alen`;
- `anew` only in the kernel a call runs, with entries 0 and a length
  that is a literal or that a requirement `lt n cap` holds below
  2^32;
- no requirement inside a body, no jump by a table.

### Gaps found, not closed

- **An array a loop or a function does not take is forgotten after
  it.** The view of memory in a body holds the regions it is given
  and nothing of the others, and the exit does not give them back.
  `batchInv` therefore passes `pre` through its power, which does
  not read it. A fix is a part of the environment for what is held
  under a body, as `kept` is for the stack; designed, not built.
- **An entry at a literal index is not checked**: the optimizer
  folds `32 * c`, and index 0 into the base, and `carr` knows an
  offset only as a SHL of a node. The test kernels index by nodes.
- **`aleaveOk`, `aenterOk`, `abackOk`, the rules under a choice and
  `ctest` have two kernels each only because a fourth kernel
  (`runMax`) was written for them and `batchInv`'s power was made a
  function**: without those they had `sortUnique` alone.
- `alast_asked` is a theorem, not a check: no mutant is a check of
  it. A code that returns on a path that has not tested a
  requirement is refused by the generator, and a proof without the
  fact does not build; neither is in a tamper file.
- The mutants change what the generator says of the artifact's code
  (a state, a list, a witness, a fact), not the code: its table is
  the artifact's, so no mutant here proves a table of its own
  honest. The mutants of codes are `RegionTest.lean`'s.

### `tests/array`: the four kernels

`make -C tests/array check`: 26 s after the library, process peak
625 MB, group peak 1,114 MB. Each theorem depends on `propext` and
`Quot.sound` (`#guard_msgs` in `Arr/Statements.lean`).

| kernel | what it takes | bytes | baseline, bytes | mean gas of 5,000 calls | baseline |
|---|---|---|---|---|---|
| `sortUnique` | a function with a loop that stops, a store under a choice, a second region, a hash of a region | 578 | 839 | 16,509 | 34,744 |
| `layer` | two regions, a hash of words beside them, a hash of a region | 253 | 604 | 2,354 | 5,918 |
| `batchInv` | a function, a loop that does not read its array, a loop from the last entry | 500 | 812 | 27,888 | 45,591 |
| `runMax` | a loop that stops, a store under a choice | 244 | 549 | 2,244 | 5,134 |

Commands: `evmrun diff <baseline> <code> 1 0 <selector> in:<file>`,
5,000 calls of `array-rs sort` (the sort) or `array-rs words` (the
others) and one call whose array is said to be 2^32 words long, on
which code and baseline revert alike; every call at its model's
price (`evmrun cost`, with `path:any` for `batchInv`, whose costlier
path multiplies on each of the power's 254 turns). The baselines are
Solidity written here from the Lean functions, nothing `unchecked`:
they copy the call's array to memory where the function does.

By the word (`array-rs one <n> <kind>`, `evmrun gas`, the difference
between 20 words and 10 over 10):

| | code, no word | baseline | code, a word more | baseline |
|---|---|---|---|---|
| `layer` | 246 | 1,206 | 215 | 486 |
| `batchInv` | 25,153 | 38,265 | 273 | 732 |
| `runMax`, rising | 206 | 882 | 293 | 638 |
| `runMax`, falling (a store each) | 206 | 882 | 300 | 621 |
| `sortUnique`, in order | 362 | 1,267 | 814 | 1,595 |

A turn of `layer`'s pairs is 218 in the model, which each call is
held to: that is this kernel's turn, two reads and a store with
their tests and one hash of two words, not the held-out verifier's
Merkle layer, whose row of the bar stays not built.

### The sort beside c-1 and the code by hand

The same inputs as c-1 (`/tmp/adder-dx/sort`: 5,000 calls, 209 edge
calls, 200 calls each of 19, 22 and 31 words), `evmrun diff` against
`SortOnly` and `evmrun gas`. c-1's kernel and c-2b's are the same
function; c-2b's is checked.

| | `SortOnly` (solc) | by hand, `checked` | c-1, the optimizer | c-2b, the optimizer, proved | c-2b of c-1 | of `checked` |
|---|---|---|---|---|---|---|
| bytes | 770 | 386 | 577 | **578** | 1.002 | 1.50 |
| mean, the 5,000 calls | 89,531 | 42,182 | 42,579 | **42,741** | 1.004 | 1.013 |
| mean, the 209 edge calls | 71,111 | 34,368 | 35,448 | **35,587** | 1.004 | 1.035 |
| 19 words, a call (bar 31,232) | 59,771 | 28,393 | 28,971 | **29,098** | 1.004 | 1.025 |
| 22 words | 75,439 | 35,690 | 36,207 | **36,355** | 1.004 | 1.019 |
| 31 words (bar 68,312) | 132,578 | 62,102 | 62,214 | **62,425** | 1.003 | 1.005 |
| a shift of the sort (bar 183) | 380 | 166 | 154 | 154 | 1.000 | 0.93 |
| 31 words in order, a call | 43,679 | 22,686 | 25,028 | **25,239** | 1.008 | 1.11 |
| no word; one word | 1,022; 1,580 | 235; 598 | 364; 810 | 362; **811** | 0.99; 1.001 | 1.54; 1.36 |

The identity check and the function laid in place cost the sort 127
gas at 19 words and 211 at 31 over c-1, about 7 an outer turn, and a
byte; a shift is the same 154. The three bars stay met. Against the
hand code every row but the shift loses, as in c-1 and by a little
more. Where the 7 an outer turn go was not looked into: the length a
function leaves is now a word of its own beside its base.

### The rules, each with a mutant refused and two kernels

`make -C tests/array tamper`: 341 checks of something wrong in four
files, each kept by the generator because the checker refused it and
refused again by Lean's kernel (`decide +kernel`, `= false`). The
generator fails where a rule named in the Makefile has no mutant
refused or is not taken by the kernel's code. S, L, B and M are
`sortUnique`, `layer`, `batchInv` and `runMax`.

| rule | taken by | a mutant refused |
|---|---|---|
| `zeroOk`, `newOk` | S, L, B, M | word 0 said to hold another word; a region as long as another node says |
| `carr` LT, SHL, ADD, MUL, MLOAD, MSTORE | S, L, B, M | the index or the array of a test, the index of an offset, the word under a test, the node of a read, the array a store leaves: each changed in the witness |
| `carr` SHL of a length (`size`), KECCAK256 of a region | S, L, B, M | the array a size is of; the node a hash is |
| `carr` ADD of a size: the next region's start | S, L | a region's start read as the next's |
| `ctest`, an address and a word under a choice's test, a store under a choice | S, M | the array a store leaves, changed, in a turn that stores under a choice |
| `aforkValOk`, `arevertOk` | S, L, B, M | a branch on another node; its sides exchanged; a REVERT with other bytes, or on the path where the requirement holds |
| `aentryOk`, `aforkOk`, `astepOk`, `aexitOk` | S, L, B, M | a loop from another word, of another array, of another count; a turn that leaves another word or array; a slot kept from below read as the one under it |
| `aleaveOk`, `readOk` under facts, `signOf` of a stop | S, M | a way out on the path where the turn goes on; the end of a turn read without how the test came out; a turn that comes back where it stops |
| `achooseOk` | S, B, M | a side joined as the other side of its test |
| `aenterOk`, `abackOk` | S, B | a function given another word or array, or said to return another |
| `alastOk` | S, L, B, M | a RETURN a step sooner; a region said to hold another array |
| `alast_asked` | S, L, B, M | none: a theorem (above) |

Each rule that changes a view (`aentryOk` to `abackOk`, `asegOk`,
`achooseOk`) is also refused on a state with one thing wrong: another
offset in the code, a slot read as the next node, a length read as
another array's, a region's start read as the next's, a region said
to hold another array.

### What the theorems do not say

Each theorem states a kernel written by hand in `Kernel.lean`'s
language, so that language is read with it (`Arr/Statements.lean`
says so): this is not the trust boundary of an example. That a
kernel is the Lean function beside it is compared on sample calls
(`#guard agree`) and not proved; that it is the Solidity baseline is
5,000 runs. The hash is a parameter. The model's memory has no end:
that a call's arrays fit what a real call can pay for is not said.
Nothing is said of gas.

### Not done

- `Refine.lean` over arrays: with it the optimizer may share and
  rewrite across an array again.
- A real CALL with a region's frame (`Call.lean`).
- The reader of ordinary functions over `Array Nat` (c-3, with
  `Plain.lean`'s nine lines, approved and not yet written), the
  accesses with no test.
- The two gaps above: an array kept across a loop that does not take
  it, and an entry at a literal index.

### What was run

All under the watch (8 GB a process, 12 GB together),
`LEAN_NUM_THREADS=3`. None was killed. Builds that failed on the way
and were fixed: the sort's generated file, twice (a region's length
unfolded by the elaborator, now a definition of its own; a body left
for Lean to infer in `aleave_transfer`, now named).

| command | result | time | process peak | group peak |
|---|---|---|---|---|
| `make lean` | built | 37 s | 2,105 MB | 2,426 MB |
| `make -C tests/array regen` | four artifacts and their files | 326 s | 1,057 MB | 1,061 MB |
| `make -C tests/array check` | passes | 26 s | 625 MB | 1,114 MB |
| `make test` | 53 tests of `adder` | | | |
| `make check` (2 at a time) | 18 directories pass | 642 s | 2,829 MB | 6,204 MB |
| `make rerun` (4 at a time) | every artifact byte for byte | 518 s | 1,299 MB | 2,315 MB |
| `make heldout` | passes | 184 s | 2,736 MB | 2,804 MB |

`make -C tests/array regen` took longer than five minutes and was
not asked about first: its time was not known before it ran.

## Step c-3, first part: the checkpoint, 2026-12-10

Stopped at its checkpoint: what the reader writes does not pass the
check of a kernel against itself. Nothing was built: no line of
`Plain.lean`, no reader of `Array Nat`, no held-out function.

What was tried is a kernel of `runMax` written by hand in the shape
`comp` gives a `for` over words today (a node for each occurrence of
an expression, the stop `ite c 1 0`, each assignment `ite c old new`
on the `break`'s test, what a turn takes from outside carried in its
state). It agrees with the Lean function on the sample calls
(`#guard agree`). The shape is measured, not assumed: a function of
words alone that reads `cd at_` three times in a `for` is read as a
body with `.read 2` three times.

| cause | where it stops | seen by |
|---|---|---|
| A `break` after an entry is set: `aite brk a (aite low raised a)`, a choice of arrays over a choice | the optimizer: "a choice of arrays that is not an array with an entry set or as it was is not laid out" | `adder lean` on the kernel's graph |
| `a[i]!` written three times: three `aget a i`, equal and apart | the lower check, at the LT that reads the second: the word on the stack is the first's (`.is 6`), the node names `10` | `GenArr structured`, the first cause taken out by hand |
| An array a loop only reads is carried, and read after it by its old name | the gap of c-2, second part: an array a loop does not hand back is forgotten | not run: the two above come first |

The second is the one that decides. The optimizer shares the three
reads, as it must (one MLOAD), so the code computes a kernel that is
not the source node for node. For words that is what `Refine.lean`
proves: the low kernel computes the source. For arrays there is no
such layer, and the check is of the source itself.

Three ways on, none taken:

- `Refine.lean` over arrays: the low kernel of arrays computes the
  source. The one that removes the cause, and the constraints of
  c-2, second part, with it (no two equal nodes, an array read as
  its loop's output); the first and third causes become the
  optimizer's to write as it likes. The largest.
- The lower check knows equal nodes as one (`exactIs` up to
  structure). A change to `Check.lean`'s side for one shape; the
  first and third causes stay.
- `comp` shares nodes as it writes. Every kernel read today changes,
  and its generated file with it; the first and third stay.

## Step c-3, the upper check of arrays (`c-3-refine`), 2026-12-10

The way taken from the checkpoint is the first: a kernel that keeps
arrays is checked in two layers, as a kernel of words is. The code is
checked against the copy of the kernel the optimizer lowered
(`Region.lean`, `ArrLoop.lean`, unchanged), and the copy against the
kernel (`RefineArr.lean`, new). The theorem names the kernel alone.
The three causes of the checkpoint are gone: `runMax` in the shape the
reader would write is proved, with `diff` and `cost`, and so is the
sort with its array read by its old name. `Lang.lean`, `Plain.lean`,
`Evm.lean`, `Check.lean`, `Region.lean`, `ArrLoop.lean` and
`Refine.lean`: no line changed.

### The upper check

Both are kernels of `Kernel.lean` with the same bodies by number, on
the same loops' meaning and the same `Env`. The relation is equality:
a node of the copy is the same word and the same array as the source
node it stands for (`Same`). Nothing is said of bounds, so nothing of
`Refine.lean`'s machinery for residues is here; a kernel that keeps
arrays computes on words.

The certificate is a map for the kernel and for each body: for each
source node the node of the copy it is, or nothing (`M` lines of the
facts, a `Trie Nat` in the file). Beside it, for each body, the arrays
of its state every turn leaves as they were (`keeps`), which the
generator computes and the check holds.

| rule | what it accepts | sound by |
|---|---|---|
| `sentOk` | the copy's node is the source node with each name sent through the map; an array name is compared as `rootOf` gives it | `sent_sound`, `evalNode_sent` |
| `rootOf`, `keepOkA` | an array a loop of the copy took and every turn left as it was is, after the loop, the array before it: at the end of a turn the body's array is its parameter | `rootOf_sound`, `turn_keeps`, `turns_keep`, `LoopsKeep` |
| `mergeOk` | `aite c x (aite c2 x2 y2)`, `y2` the array `x` is, for `aite (and (iszero c) b) x2 x` in the copy, `b` being `c2` where that is 0 or 1 (`isBit`) and its ISZERO twice where not | `merge_sound`, `bitFor_sound`, `land_bits` |
| `endsOkA` | what the copy's body leaves, and where it stops, are the source's under the map; neither asks | `turn_same`, `applied_same` |
| `wordsOkA`, `reqsOkA` | the outputs and the requirements, paired | `arr_refine` |

Two source nodes written alike are one node of the copy under
`sentOk`: sharing needs no rule of its own. The bodies are joined one
after another (`EntryA.of`, `EntriesA.succ`, `loopsOf_same`): with the
bodies below it the same and keeping what is said, a body's turn and
its call are the source's on every state, so the two kernels have the
same `loopsOf`, as values. Then `arr_refine`: the copy reverts where
the source does, with the same bytes, and returns what it returns.

Each node is one `nodeOkA`, a unit's nodes one `decide +kernel` per
400. A generated file's upper part is its source nodes and tries, the
maps, 13 to 25 statements for the kernel and a term; `lake build`
reads the largest (`SortReadArtifact.lean`) in 2.6 s, the lower part
with it.

Written, proved and taken out again, having no user: a choice between
an array and itself (`aliasOk`), a choice with its sides exchanged
under ISZERO (`flipOk`). The optimizer writes neither.

### The optimizer

`Shared::of` already shared equal nodes of a kernel with arrays; the
facts then named source nodes, which held only while nothing was
shared. Now the copy with its arrays is kept (`Low`), written as graph
text (`<name>.low`, an artifact), and the `A` lines name its nodes.
Before its arrays become memory the copy is made ready
(`arrays::tidy`):

- an array read after a loop that took it and left it as it was is
  read as what the loop left, whose node is put beside the loop's
  first (`carried` says which arrays a body leaves so);
- a choice of arrays over a choice is one choice, made where the
  choice inside is when the outer test comes before that: the store it
  becomes must come before the branch on the `break`'s test, or the
  way out of the turn has no array to leave ("a way out of a turn
  leaves a value that is not computed by then", the layout's refusal
  met on the way);
- what no root then needs is left out.

A copy `tidy` does not change is the copy as before, so the four
kernels by hand are laid out byte for byte. A kernel with arrays has
the one copy, shared: as written it may read a node twice, and sums at
once are not something the upper check knows.

### The checkpoint's causes

| cause at the checkpoint | now |
|---|---|
| `aite brk a (aite low raised a)` refused by the optimizer | one choice in the copy, `mergeOk` in the check |
| three `aget a i` refused by the lower check | one node of the copy, three entries of the map to it |
| an array read by its old name after a loop that only reads it | the loop's node in the copy, `rootOf` in the check |

### The kernels

`tests/array` holds six: the four by hand and two as a reader would
write them, `sortRead` (the sorted array named after the counting loop
as before it, `raw[i]!` a node each time) and `runMaxRead` (the
checkpoint's kernel: `a[i]!` three times, every assignment a choice on
the `break`'s test, the array's too, `n` carried, the stop `ite brk 1
0`). Both agree with the Lean functions on the sample calls (`#guard
agree`) and are held to the same Solidity as the hand kernels.

| kernel | source nodes | nodes of the copy | bytes | modelled, the costlier path | mean of 5,000 calls | baseline |
|---|---|---|---|---|---|---|
| `sortUnique` | 86 | 86 | 578 | 1,173 | 16,509 | 34,744 |
| `layer` | 36 | 36 | 253 | 563 | 2,354 | 5,918 |
| `batchInv` | 61 | 60 | 500 | 629 | 27,888 | 45,591 |
| `runMax` | 41 | 41 | 244 | 497 | 2,244 | 5,134 |
| `sortRead` | 88 | 86 | 578 | 1,173 | 16,509 | 34,744 |
| `runMaxRead` | 45 | 42 | 247 | 501 | 2,208 | 5,134 |

Commands: `adder lean` on each graph; `make -C tests/array cost`
(`evmrun diff` on 5,000 calls and one that reverts, every call at its
model's price, then `evmrun cost`). The four by hand: `.hex`, `.ir`,
`.plan` and `.gas` are c-2b's files byte for byte (`git diff`), so
every figure of c-2b stands, the sort's table beside `SortOnly` and
the code by hand among them (578 bytes; 29,098, 36,355 and 62,425 at
19, 22 and 31 words; a shift 154): not run again. `sortRead` is laid
out as `sortUnique`'s code, byte for byte (`cmp`). `runMaxRead` is 3
bytes and 4 modelled gas over `runMax` on the costlier path and 36
under it in the mean: its test is the ISZERO of the entry where the
hand kernel has `0 < entry`, and where the difference goes was not
looked into further.

### The rules, each with a mutant refused and two users

`make -C tests/array tamper`: 575 checks of something wrong in six
files, 50 of them of the upper check, each kept because the check
refused it and refused again by Lean's kernel. S, L, B, M are the hand
kernels, SR and MR the two read; T is `RefineArrTest.lean`, two
kernels and their copies written by hand with the theorem that each
copy does what its kernel does, and eight copies or certificates
refused.

| rule | taken by | a mutant refused |
|---|---|---|
| `sentOk` | all six, T | a source node said to be the copy's next node; two source nodes that differ said to be one; in T, two reads said to be one where the copy reads another array |
| `rootOf` through a loop | SR, T | the loop said to leave no array as it was; in T, the read of what another loop left |
| `keepOkA` | all six, T | a body said to leave as it was an array a turn of it writes |
| `mergeOk` | MR, T | the outer test, the inner test, or the array the inner choice ends in, said to be another; in T, the copy's test without the ISZERO, an inner test that is no bit joined as it is, an inner choice that ends in another array |
| `endsOkA` | all six, T | a word or an array a turn leaves, or the node that stops it, said to be another |
| `wordsOkA`, `reqsOkA` | all six | an output, or what is asked, said to be of another node |

The inner test that is no bit is the mutant that matters: with 2 for
it, `and (iszero 0) 2` is 0, and a copy that joined the tests as they
are would leave unset an entry the source sets.

### What the theorems do not say

As c-2, second part: each states a kernel in `Kernel.lean`'s language,
which is read with it. That a kernel is the Lean function beside it
is sample calls, not a proof, and for the two written as a reader
would there is no reader yet: they are written by hand in its shape.
That it is the Solidity is 5,000 runs. The hash is a parameter, the
model's memory has no end, nothing is said of gas. The copy
(`<name>.low`) and the maps are not read: both checks are of them.

### Not done

- `batchInv` still hands `pre` to its power, which does not read it.
  The upper check follows an array through a loop that leaves it, not
  through a function, and the lower check still forgets an array a
  loop or a function does not take: that is `Region.lean` and
  `ArrLoop.lean`'s to learn, with a rule, a mutant and two users, and
  was not started.
- `rootOf` through a call; a body of the copy with other arrays than
  the source's; a body that asks; residues or sums at once in a
  kernel with arrays.
- `Plain.lean`'s nine lines, the reader of `Array Nat`, the held-out
  `queries` and `batchInv` from functions: c-3a, next.

### What was run

All under the watch (8 GB a process, 12 GB together),
`LEAN_NUM_THREADS=3`. None was killed by the watch. Stopped by hand:
the first `make rerun`, a minute in, because it compares with what is
committed and the new facts were not yet; run again after the commit.
Refused on the way: `runMaxRead`'s first layout (the store after the
branch that leaves, above).

| command | result | time | process peak | group peak |
|---|---|---|---|---|
| `adder lean`, `runMaxRead` alone | 247 B | 61 s | 910 MB | 910 MB |
| `adder lean`, `sortRead` alone | 578 B | 55 s | 164 MB | 164 MB |
| `adder lean`, the four by hand at once, then `runMaxRead` | each as committed | 209 s | 678 MB | 680 MB |
| `make -C tests/array proofs` | six files | 13 s | 1,244 MB | 1,302 MB |
| `make -C tests/array tamper-run` | 575 refused | 9 s | 449 MB | 508 MB |
| `make -C tests/array cost` | `diff` and `cost` pass | 21 s | 622 MB | 734 MB |
| `make test` | 56 tests of `adder` | | | |
| `make check` (2 at a time) | 18 directories pass | 251 s | 2,569 MB | 3,091 MB |
| `make rerun` (4 at a time) | every artifact byte for byte | 458 s | 1,348 MB | 1,841 MB |
| `make heldout` | passes | 31 s | 116 MB | 123 MB |

`make check` ran before `RefineArrTest.lean` lost its import of the
generator (a map it now builds itself); `make lean` was run after, and
passes.

## Step c-3a, the reader of `Array Nat`, 2026-12-10

A function that keeps arrays is now an ordinary Lean function, and the
theorem of its code states that function. `tests/array`'s four are
read so, and two functions of the held-out verifier.

### `Plain.lean`: nine lines, trusted

The nine lines approved above (three of header, `arrBytes` with its
doc), and nothing else. The header's three stand one sentence later
than the proposal placed them, after the sentence on `keccakBytes`
ends, so that no line there before is changed. `Lang.lean` and
`Evm.lean`: no line.

### The reader

- `DoArr.lean` (515 lines): `Ap`, a `do` body that keeps arrays: a
  word's binding (`WOp`: an expression, `aget`, `alen`, `ahash`, the
  loop's `idx`), an array's (`AOp`: `anew`, `aset`), a requirement, a
  join of an `if`, a `for` with its words and arrays, a call.
  `Ap.run` is what it means, on Lean's arrays; `Ap.kernel` the kernel
  it compiles to; `Ap.checked` what the compiler takes.
- `ArrPlain.lean` (1,652 lines): `arr_plain`, that the kernel of a
  body that passes computes `Ap.run` of it (`propext`, `Quot.sound`).
- `Read.lean` (596 lines more): `plain_kernel f` on a function that
  keeps an `Array Nat` declares `f.body`, `f.fns`, `f.checked`,
  `f.link` (the function is `Ap.run` of the body, by unfolding),
  `f.kernel` and `f.outcome`. Read: `Array.replicate n 0`, `a[i]!`,
  `a.set! i v`, `a.size`, `keccakBytes cd (arrBytes a 0 a.size 32)`;
  an array in a `for`'s state, in an `if`, as an argument and a
  result of a `@[plain_fn]` function, a `break`.
- Every array that stands is carried by each loop and handed through
  each call, though neither reads it (`Reading.live`): the lower check
  forgets a region that a loop or a call does not take, and learns
  nothing new here. The price is a word of state for each.

### What changed below the reader

- `RefineArr.lean`: `swapOk`, with `swap_sound`. `aite c x y` of the
  source is `aite (iszero c) y x` of the copy. The lower check follows
  a store on the side its test holds; a reader's `if` with a test
  under `∨` stores where the joined test is zero, and `arrays.rs`
  (`tidy`) exchanges the sides at the store's place.
- `GenArr.lean`: a region is not said new while an array of an
  earlier region has a later version before the new array; mutants of
  `swapOk`.
- `graph.rs`: a new array is never shared with another of its length
  (two arrays of one length were one node, and one region).
- `structured.rs`: a plan names its loops and calls by the source's
  body numbers; and the cost model counted a loop's count twice
  where it is a word not on top (6 gas over the runs; found by
  `evmrun cost`, which refused the code).

### `tests/array`: four functions

`Kernels.lean` is gone, with `sortRead` and `runMaxRead`:
`Functions.lean` holds `sortUnique` (with `shift`), `layer`,
`batchInv` (with `powP`) and `runMax`, and `Statements.lean` states
each code against its function; what is read is the functions,
`Plain.lean` and `Evm.lean`.

| function | bytes | modelled, the costlier path | mean of 5,000 calls | baseline | by hand, c-3-refine |
|---|---|---|---|---|---|
| `sortUnique`, `sort.txt` | 583 | 1,172 | 17,446 | 34,744 | 578 B, 16,509 |
| `sortUnique`, `words.txt` | | | 13,849 | 28,396 | |
| `layer` | 252 | 559 | 2,358 | 5,918 | 253 B, 2,354 |
| `batchInv` | 509 | 654 | 29,485 | 45,591 | 500 B, 27,888 |
| `runMax`, `words.txt` | 244 | 492 | 2,199 | 5,134 | 244 B, 2,244 |
| `runMax`, `sort.txt` | | | 2,934 | 6,745 | |

Measured: `make -C tests/array check` (`evmrun diff`, 5,001 calls
each, one reverting, every call at its model's price; `evmrun cost`).
Against the kernels by hand the sort is 5.7 % dearer and `batchInv`
5.7 %: the arrays carried through loops and calls that do not read
them. No path of a function read is compared with a baseline it
loses to; against the hand kernel three of four lose.

Tamper: 378 cases in four files (120, 81, 89, 88), each refused by the
check and again by Lean's kernel.

| rule | taken by | a mutant refused |
|---|---|---|
| `rootOf` through a loop | `sortUnique`; `RefineArrTest.lean` | the loop said to leave no array as it was |
| `mergeOk` | `runMax`; `RefineArrTest.lean` | the outer test, the inner test, the array the inner choice ends in |
| `swapOk` | `sortUnique`; `RefineArrTest.lean` (a kernel by hand, two copies refused); held-out `sortQueries`, the same function | the test said another node; the array stored to said the one left |

`swapOk` has one function under `tests/` and one hand test: a second
function was tried (`dropZeros`: the words not zero kept at the
front) and is not there. With `if w = 0 then pure () else ...` the
optimizer stops (`Num(0) is not an instruction on words`, the `if`'s
own value a choice of two zeros); with `if w ≠ 0 then ...` the lower
check refuses the code at the ISZERO of the word. Both are gaps.

### Held out: two functions of the verifier

`.context/heldout/arrays`, guarded access throughout.

| function | bytes | baseline | calls | mean, ours | mean, baseline | ours / baseline |
|---|---|---|---|---|---|---|
| `sortQueries`, `sort.txt` | 583 | 770 | 5,001 | 17,446 | 32,541 | 0.536 |
| `sortQueries`, `words.txt` | | | 5,001 | 13,849 | 26,095 | 0.531 |
| `m31BatchInv`, no entry zero | 686 | 1,167 | 5,000 | 4,369 | 3,704 | **1.180, loses** |
| `m31BatchInv`, one entry zero (all revert) | | | 120 | 1,085 | 1,245 | 0.872 |
| `m31BatchInv`, `words.txt` (3,210 revert) | | | 5,001 | 3,306 | 2,885 | **1.146, loses** |

`make -C .context/heldout/arrays check`; the baselines are the
library's own code under harnesses written here (`SortOnly`,
`BatchInvOnly`), solc 0.8.36 there, via-IR, 500 runs. One call of
`m31BatchInv` (`evmrun gas`): 1,023 against 586 with no entry, 4,371
against 3,756 with 8, 7,709 against 6,246 with 16: an entry costs 417
against 311. The library works in place by assembly with no test of
an index; here each access tests its index, two arrays are kept, and
the inverse is computed where there is no entry. That is c-3b's
(accesses with no test), not looked into further here.

Not built of what was asked:

- **The draw of `queries`**: it hashes 37 bytes, a hash of bytes of
  words, which `Ap` and `emit_structured` do not take in a function
  that keeps arrays. `sortQueries` is the sort and the duplicates
  dropped, its draws the call's array.
- **`CM31Field.batchInvInPlace`**: written (`Arrays/Cm31.lean`, not
  imported). Lean passed 8 GB reading it, twice; the cause was not
  found (a function called with expressions for arguments, or a call
  in a call's argument, under `f.link`).

### Gaps found, not closed

- An entry at a literal index (`a[0]!`): read, and the optimizer
  folds the offset to a literal the lower check does not take as an
  address. `m31BatchInv` reads the call's word instead.
- A hash of bytes of words in a function that keeps arrays.
- A call in a side of an `if`; an array carried by a loop through a
  call in its turn; an array a function takes and does not return; a
  `throw` or a new array in a loop or a function; `plain_kernel f
  called`; a loop in a loop but through a function.
- The two of `dropZeros` above.

### What the theorems say, and do not

`sortUnique_bytecode cd : Runs cd sortUniqueCode (.of (sortUnique cd
(cd 4) (cd 36)))`, and so each: every call, no hypothesis, `propext`
and `Quot.sound`. Not said: that a function is the Solidity beside it
(5,000 runs) or the library's; anything of Keccak-256 (the hash is a
parameter); gas; memory has no end in the model. A function's array
is Lean's, as long as the call says: that the code reverts on a
length of 2^32 or more is the function's own `throw`.

### What was run

Under the watch, `LEAN_NUM_THREADS=3`. Killed or stopped, first:

- `lake build` of the held-out functions with CM31: by hand at 7,874
  MB, three minutes in, started outside the watch by mistake.
- The same with one call of the inverse: watch, 65 s, 8,266 MB.
- The same with the inverse written into its caller: watch, 53 s,
  8,552 MB.
- `make check`, first time: the harness's ten minutes ended it in
  its last directory (`examples/imt`), no failure before; run again.
- Refused on the way: the generator on `sortUnique`, `batchInv` and
  `m31BatchInv` before the changes above (each a second or so).

| command | result | time | process peak | group peak |
|---|---|---|---|---|
| `make -C tests/array regen` | four artifacts and their files | 199 s | 2,305 MB | 2,309 MB |
| `make -C tests/array check` | passes, 378 refused | 30 s | 1,737 MB | 3,150 MB |
| `make -C .context/heldout/arrays regen` | two artifacts and their files | 306 s | 2,301 MB | 3,097 MB |
| `make test` | 57 tests of `adder` | | | |
| `make check` (2 at a time), second time | 18 directories pass | 234 s | 2,514 MB | 3,029 MB |
| `make rerun` (4 at a time) | every artifact byte for byte | 611 s | 891 MB | 1,324 MB |
| `make heldout` | passes, `arrays` among them | 229 s | 2,659 MB | 3,143 MB |

`make check` ran before `RefineArrTest.lean` got its third kernel;
`make lean` was run after, and passes. The held-out regen passed five
minutes by six seconds, not asked for first: the sort alone had been
taken for two to three.

## Step c-3a, completed: what the kernel unfolds, a hash by parts, 2026-12-10

Two things c-3a left: `CM31Field.batchInvInPlace`, which Lean passed
8 GB reading, and the draw of `queries`. Both are built and proved.
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean`: no line. No
new rule of the checker.

### The 8 GB: two things the kernel unfolded

`f.link` is `Ap.run … body = f cd …` by `kernel_rfl`. The kernel
unfolds the taller side first and, of two heads as tall, both; and
where it must bring `Nat.mul x 4294967296` on an `x` it cannot
compute to a head, it counts the literal down. `wshl 32 x` is that
product. `Cm31.lean` is the first function that shifts in a
requirement (`wshl 32 im`, the two halves of a word) and passes a
shifted word to a function. Found by cutting the function down under
`adder.kernelSeconds` and a watch of 4 GB:

- **A requirement.** `Ap.run`'s `.req` gave `cond orElse (ite …) (ite
  …)`, and the function has the `ite` bare. The kernel, the two sides
  apart by the `cond`, unfolded the function's `ite`, and with it the
  instance that decides its test, the shift inside. `.req` is now two
  cases, each an `ite` whose test and instance are the function's, so
  the two sides are matched argument by argument.
- **A word a function takes.** `bindL` bound it to `nth ws 0`, a
  lookup shorter than the function's arithmetic, so the kernel
  unfolded the arithmetic to meet it. It now matches on the list
  (`w :: ws`), and the argument stands in the environment as it is
  written. `bindL_word` keeps the old equation for the proofs.

After the first alone the whole file still passed 8 GB (8,417 MB, 75
s, killed); after both it reads in a second at 1,414 MB. The source
was not changed. `ReadTest.lean`'s `shifted` holds both forms under
`adder.kernelSeconds 20`.

What this does not settle: a term on which the kernel must still
count a literal down (a product by a large literal that is in a
position neither rule above covers) would do the same; none is known.

### A hash of bytes of words, and counts written out

- `ecomp` takes `E.hashOf`: its words by `ecomps`, one node `.hash
  words cuts`. `ecomp_ok` with `ecomps_ok`. The checker's rule for a
  hash by parts is the one `tests/hash` and `examples/sphincs` use.
- `emit_structured` refuses, in a kernel that keeps arrays, only the
  hashes at a computed place; `hash_of` stores the parts from offset
  32 on there, so that the word at 0 stays 0.
- `Read.lean`: `for k in [0:8]`, and `min r 8`, with the count
  written out; the `i` of such a loop as an index.
- `Do.lean`: `hi2` bounds `wshr x y` by `y`'s bound, so that a count
  made by a shift is known below 2^32.
- `ReadTest.lean`'s `drawn` has all four.

### The optimizer

Each needed by `queries` or `cm31BatchInv`, none for gas; every
artifact committed is laid out byte for byte (`make rerun`).

- `tidy` (`arrays.rs`) keeps every result of a call one of whose
  results is read: an array a function returns that nobody reads
  left the call with a result missing ("every result of a call is
  kept").
- `swapped_up` (`codegen.rs`): where the search of arrangements finds
  none within its moves and the stack is deep, the operands are
  brought up without a search, two swaps each. `queries`'s loop enters
  with eight words. Not the cheapest way; three unit tests.
- A turn whose stop is a choice no other node of the turn makes: the
  stop is a root of what the turn reaches (`Lowered::stop_branch`,
  `stop_alone`), so that the turn leaves on a way of its own.

Not under a kernel of `tests/`: these three paths are taken by the
held-out functions alone. A test kernel for each is owed.

### Held out: `cm31BatchInv` and the whole of `queries`

`.context/heldout/arrays`, guarded access throughout. The baselines
are the library's code under harnesses written here (`BatchInvOnly`,
`SampleOnly`, which calls `PcsVerifierOpen._sampleQueryPositions`).

| function, inputs | bytes | baseline | calls | mean, ours | mean, baseline | ours / baseline |
|---|---|---|---|---|---|---|
| `cm31BatchInv`, no entry zero | 1,039 | | 5,000 | 7,649 | 5,952 | **1.285, loses** |
| `cm31BatchInv`, one entry zero (all revert) | | | 120 | 1,567 | 1,700 | 0.921 |
| `cm31BatchInv`, `words.txt` (3,210 revert) | | | 5,001 | 5,085 | 4,339 | **1.172, loses** |
| `queries`, 19 asked | 815 | 914 | 1,500 | 32,172 | 59,436 | 0.541 |
| `queries`, 22 asked | | | 1,500 | 39,939 | 75,142 | 0.532 |
| `queries`, 31 asked | | | 1,500 | 67,353 | 131,166 | 0.513 |
| `queries`, 1 to 40 asked | | | 1,000 | 39,998 | 76,662 | 0.522 |

`evmrun diff` of each file (`make -C .context/heldout/arrays diff`),
every call agreeing, and `evmrun cost` on each (`make … cost`): the
model's gas is the run's. From the means, between 19 and 31 asked, a
query more costs 2,932 here and 5,978 there (the sort is quadratic,
so this is no constant). No file of `queries` has a call that
reverts. `cm31BatchInv` loses as `m31BatchInv` does and for the same
reasons (each access tests its index, two arrays kept): c-3b's.

`queries` is `fill` (eight draws of a word into the array) under a
loop of `(nQ + 7) >> 3` hashes of 37 bytes, then the sort and the
duplicates dropped; it returns the count, the hash of the array, the
digest and the counter left. It is not the library's function for a
log of 256 or more (the library's checked subtraction panics), nor
for a counter or a number asked of 2^32 or more.

### What the theorems say, and do not

`cm31BatchInv_bytecode` and `queries_bytecode`: `Runs cd code (.of (f
cd …))` for every call, `propext` and `Quot.sound`. Not said: that
the function is the library's (runs alone, under the harnesses, on
the inputs above); anything of Keccak-256; gas; memory has no end in
the model.

### Not done

- `swapOk`'s second user in `tests/array` (`dropZeros`): not looked
  into again. Its two causes stand as found in c-3a (a `Num(0)` in
  `words.rs`, and the lower check refusing at an ISZERO).
- Test kernels for the three paths of the optimizer above.
- A hash at a computed place in a kernel that keeps arrays; an entry
  at a literal index; the rest of c-3a's gaps.

### What was run

Under the watch, `LEAN_NUM_THREADS=3`. Killed or stopped, first:

- `Cm31.lean` whole after the first cause alone: watch, 75 s, 8,417
  MB.
- Four cut-down copies of it killed by a limit lowered to 4 GB on
  purpose, 9 to 11 s each (3,973 to 4,010 MB): the limit was the
  probe.
- `adder` on `queries`, with a first form of the stop's fix: ended
  with exit 137 after 385 s at 4,899 MB, not by the watch. Over five
  minutes and not asked for first. A 25 s run of the same outside
  the watch, stopped by hand at 5.3 GB.
- Refused on the way: `adder` on `queries` three times (a result of
  a call missing, no arrangement, a turn that does not leave), the
  generator on `cm31` once, the reader on `queries` four times.

| command | result | time | process peak | group peak |
|---|---|---|---|---|
| `lake build` of `Cm31.lean`, both causes fixed | read | 1 s | 1,414 MB | 1,468 MB |
| `adder lean` on `queries` | 815 bytes | 279 s | 2,099 MB | 2,099 MB |
| the generator on `cm31`, on `queries` | each artifact's file | 8 s each | 1,331 MB | 1,385 MB |
| `make test` | 60 tests of `adder` | | | |
| `make check` (2 at a time) | 18 directories pass | 821 s | 2,998 MB | 8,869 MB |
| `make rerun` (4 at a time) | every artifact byte for byte | 595 s | 2,207 MB | 3,883 MB |
| `make heldout` | passes, `arrays` with four functions | 260 s | 2,991 MB | 4,557 MB |

`make check` built the library again after `DoArr.lean` changed,
which is its time and its group's peak. The commit of the first
cause alone was cut from the finished files and not built by itself.

## Step c-3b, first part: bounds and the accesses with no test, in the checker, 2026-12-10

The step was cut where its message allowed: the checker's rules,
their soundness and a test by hand are in; the optimizer, `GenArr`,
the mutants of the tamper files and every measure are not. No
artifact changed and no gas figure moved. `Lang.lean`, `Plain.lean`
and `Evm.lean`: no line. `Check.lean`: 73 lines added after
`aforkValOk`, none changed.

### An access with no test (`Check.lean`, `Facts.lean`)

`fsegOk μ c F n a b w` is `asegOk` given `F`, pairs of an index node
and an array node. Where `astep` refuses, `farr` takes an MLOAD or an
MSTORE at `entry j x` whose region holds an array as long as one `x`
is given with (`givenIn`, by `sameLen`): the read is `aget a x`, the
store leaves `aset a x y`. The tested forms stand as they were and
are tried first, so an access with nothing given is checked as
before.

`fseg_to` is `aseg_to` with one premise more: `Within`, that each
index given is below its array's length in the view. `store_ok`'s
end was cut out as `region_stored` (`Region.lean`), which both
stores use.

### Bounds, and why they are sums

The message's fact was `le (x c y)`, `x + c ≤ y` between two nodes.
Three things in the functions at hand are not of that form: `layer`
reads at `2i` and `2i + 1` below a length that is `2n`; a loop's
index is its count less the turns left, and the count is a value of
the view around the body, no node of it; an array's length is no
node at all. So a bound is `l ≤ r` with each side a sum over Nat of
quantities with coefficients and a constant (`Side`), a quantity
(`Qty`) being a node, a literal, an array's length or a `ghost`, a
value the view around a body fixes. A second form says a node is
zero or is not (`sign`). There is no subtraction and no normal form.

Nothing is searched for. `follows known uses l r` is given which
known bounds to add and how many times each, and checks `l + Σ λ·rᵢ
≤ r + Σ λ·lᵢ` quantity by quantity (`coversTs`); `follows_le` is
its soundness. Where a bound comes from is named (`Why`, `derive`,
`derive_sound`):

| `Why` | the bound |
|---|---|
| `known`, `flip`, `both`, `neither` | a test the path passed (`K`), through ISZERO, AND, OR |
| `below`, `equal`, `some` | an LT or an EQ whose sign is known; a node not zero at least 1 |
| `num` | a number, either way |
| `turns` | the turns left at least 1, in a turn (`ctr`) |
| `subUp`, `subDown` | `a - b` where `b ≤ a` is owed |
| `addUp`, `addDown`, `mulUp`, `mulDown` | a sum, a product by a number; the lower bound where it is owed a word |
| `shrUp`, `shrDown` | a shift right by a number |
| `made`, `long` | an array's length: the node it is made with, another array's (`sameLen`) |

`owes` runs a list of them, each seeing those before; `withinOk`
asks `x + 1 ≤ len a` of each pair by `follows`; `within_sound` gives
`Within`.

### Through a loop, a function (`ArrLoop.lean`)

A loop has bounds that hold at its head (`inv`). `floop_leaves` is
`aloop_leaves` with them: a turn is given them and owes them of the
state it leaves, whether it goes on or stops, and the exit has them.

| check | theorem | what is owed |
|---|---|---|
| `entryOwes` | `entry_bounds`, `enter_bounds` | each bound of `inv` read where the loop or the function is entered: a parameter is its argument, the turns left the count, a `ghost` the quantity of the caller it is said to be |
| `roundOwes` | `round_sound` | each bound of `inv` of the next state: a parameter is the node the turn leaves, the turns left one fewer (the 1 goes to the other side) |
| `exitOwes` | `exit_bounds` | a bound after the loop, matched against one that follows from the body's where it ends (`vias`) |
| `backOwes` | `back_bounds` | the same after a call of a function |

Two more went in for a turn whose stop is an OR, neither used yet:
`signOf` reads an OR (not zero where a side is known so, zero where
both are), and `areadOk` reads a state again with regions (`aunder`,
`aread_regions`).

### The test by hand (`FactsTest.lean`)

155 bytes written by hand: `n` zeros, a loop that stores `i` at `i`
and adds the entry, a second that adds the entries; neither tests an
index. `run : Runs cd ctx.code (goal cd)` for every call, `propext`
and `Quot.sound`. The first loop's bounds are the turns left at most
`n`, `n` at most the length, and the `n` around it at most the
length; the last is what says, after it, that `n` is at most the
length of the array it leaves, which the second loop enters with.

Refused there, each by `decide +kernel`, `= false`: the turn with
nothing given, given another array, or by `asegOk`; the index owed
without the counter's bound, with it outside a turn, or without the
premise of its difference; the turns left as an index; the second
loop entered with nothing known; three wrong bounds after the first
loop; a turn that leaves another array without `long`; a bound a
turn breaks, one false at the entry, an array made with another
node.

### What the theorems do not say, and what has no user

- No artifact passes through any of this: the rules' one user is a
  code written by hand, with no upper check after it. The rule of
  this repository, two unrelated users and a mutant refused in a
  tamper file for each rule, is not met yet.
- `enter_bounds`, `backOwes` with `back_bounds`, and `aread_regions`
  are proved and used by nothing. Of `Why`, the test takes `made`,
  `long`, `turns`, `subUp`, `num` and `addUp`; the others are proved
  and not taken.
- A region's capacity is its array's length, so a store with no test
  is owed the bound a read is. Where the index is a count of entries
  kept so far, below a length only by the reason the count is (the
  positions kept in `sortUnique`), the store stays tested.
- A bound of a node that is a choice whose test is not known.

### Not done: the rest of c-3b

- The optimizer: which accesses a bound pays for, the certificates
  (`Why`, `uses`), the code with no LT, MUL or masked value.
- A stop that is an OR whose second side reads an entry (`j = 0 or
  raw[j-1] ≤ x`): the reader's read is eager, and it is with no test
  only if the optimizer cuts the stop in two leaves. That is the
  shift's read, and the bar of 134 a turn.
- `GenArr`: what a segment is given, a loop's and a function's
  bounds, and a mutant for each rule.
- The measures: `tests/array` beside its tested form, the sort's
  stretch at 19 and 31, `queries` beside `SampleOnly`, the two
  `batchInv` beside their baselines. None was run.

### What was run

Under the watch, `LEAN_NUM_THREADS=3`. Killed or stopped, first:

- `make check`, stopped by hand after 17 s (in the Rust tests) to
  take a sentence back out of a header, and started again.

No run was killed by the watch.

| command | result | time | process peak | group peak |
|---|---|---|---|---|
| `make lean`, before the last change to `outOk` | 37 jobs | 42 s | 1,974 MB | 2,073 MB |
| `make check` (2 at a time) | 60 tests of `adder`, 18 directories pass | 835 s | 3,012 MB | 9,333 MB |
| `make heldout` | passes | 251 s | 3,059 MB | 4,601 MB |
| `make rerun` (4 at a time) | every artifact byte for byte | 593 s | 2,203 MB | 4,599 MB |

`src/` did not change, so `make rerun` says only that; that no
tamper check changed with `signOf` reading an OR is `make check`'s
and `make heldout`'s passing. The four commits were cut from the
finished files; the first three were not built each by itself.

## Step c-3b, second part: the optimizer finds the bounds, and a stop tested a side at a time, 2026-12-11

The optimizer now finds the bounds, writes them into the facts, and
lays an entry it can pay for with no test; `GenArr` copies them into
the checks of the first part. The four functions of `tests/array` and
the four held out (`arrays`) were built again from the same sources,
no line of which changed. `Lang.lean`, `Plain.lean`, `Evm.lean` and
`Check.lean`: no line. `Facts.lean`: one reason added (`pick`), one
widened (`known` reads the path's tests through `signOf`), six taken
out. `ArrLoop.lean`: one lemma, `enter_bounds_at`, no check.

### Finding the bounds (`src/bounds.rs`)

The search the checker does not do is done here, and is not trusted.
For each unit, the kernel and each body:

- What a node is gives bounds whenever its premises are already
  known, again and again until nothing is added (`Ctx::refresh`): a
  number, an LT whose sign is known, a difference that does not wrap,
  a sum, a product, a shift, a choice whose test is settled, a length.
- A sign taken as known goes down through ISZERO and the sides of an
  OR that is zero (`assume`, `down`): a requirement of the kernel,
  for the nodes after it; a turn's stop, zero on the way that goes on.
- A bound owed (`x + 1 ≤ len a`) is sought as a sum of known bounds
  with whole multipliers, depth first to nine bounds (`prove`), and
  what is found is cut down to the bounds it used and numbered again
  (`cert`): the certificate the checker reads.
- A loop's bounds at its head are guessed from a few shapes over its
  words `v`, `w` and arrays `a` (`shapes`): a length around the loop
  at most the length inside it (`ghost`), `v ≤ len a`, `v + 1 ≤ len
  a`, `2v ≤ len a`, `v ≤ 2^32`, `v ≤ w`, `v + 1 ≤ w`. Those the entry
  owes are kept, then those a turn keeps of the next state given all
  that are left, until the set stays. After the loop each is read of
  the loop's results; a function gives back the shapes that hold
  where it ends.
- A body named in two places that do not owe the same bounds: nothing
  in the kernel is then laid without its test.

Each is a line of the facts, after the lines that say what a position
is: `BI` a body's bounds at its head, `BG` an access given with what
is known, the reasons and the sum, `BE` an entry, `BR` a turn that
goes on or stops, `BX` a loop's exit, `BK` a function's return.

An access paid for is `MLOAD` or `MSTORE` at `base + 32 i`
(`arrays::flatten`): no LT, no MUL, no word times a test. `pos.set! u`
in the sort, whose index is a count of entries kept, stays tested, as
the first part said it would.

### A stop that is an OR

`shift` stops where `j = 0 ∨ raw[j - 1] ≤ key`, and the reader's read
of `raw[j - 1]` is made whatever `j` is. Where the first side of a
stop that is an OR pays for a read on the way that goes past it
(`Finder::split_of`), the copy that is lowered has each choice on the
stop as two, the second where the first side is zero, and the store
of the turn that goes on as a store with no test past both. Three
things in the layout follow (`codegen/structured.rs`):

- `leaving` follows the side that goes on: it may leave in its turn.
  `shift` has two `LEAVE`s, one after the test of `j` and one after
  the read and the test of the entry.
- An operation on an array's memory ran on every way, where the
  source has it. One with no test of its index now stays on the side
  it is read on (`settled`), where that moves it past nothing else on
  memory: every operation on memory or loop between it and the branch
  of each side it is in is on that side too. One with its test is
  where it was.
- The checker has no new rule. It reads the code against the copy
  that keeps the arrays, where the stop is still the OR: the first
  test's sign is the OR's or leaves the second to say (`signOf`), and
  a region the path left as it was, or stored to, is read again as
  what the turn leaves under the path's tests (`areadOk`,
  `aread_regions`), before `astepOk` or `aleaveOk`.

Not done, by choice: a read under an OR that is a choice and no stop
(`i = 0 ∨ raw[i] ≠ raw[i - 1]` where the sort drops duplicates) keeps
its test, a JUMPI costing about what the test does; a store under a
choice whose index is paid for and whose turn does not stop there
(`runMax`) keeps its test too, there being no rule for a store on one
side of a branch that joins.

### Two things the optimizer does otherwise for arrays

- **No certificate of words.** A kernel that keeps arrays is checked
  against the copy with its arrays and that copy against the kernel:
  the entries `words.rs` wrote of each operation were read by
  nothing, and could not say that two choices stand for one on an OR.
  They are no longer written for such a kernel; its facts are the
  positions, the map and the bounds.
- **Lengths nothing reads.** With no test, the length of an array is
  read by nothing in many bodies, and lies dead in what a loop leaves
  and in what a function is given. Five dead copies at once, or three
  in a stack of twelve, are dropped one at a time before the search
  for a layout (`dropping_first`): the search failed on them after
  all its work, each time, and `queries` was not laid out in 25
  minutes. Fewer are left to the search, which is cheaper where it
  ends (dropping first at three: 57 gas a call of the sort more).

### `GenArr`

It finds nothing. A stretch `astep` refuses is tried with the pairs
of the unit's `BG` lines, cut down to those it needs (`fsegOk`), and
the certificate is copied with each bound it takes as known named by
its place among the bounds of the path (`Cert.over`, `withinOk`,
`within_sound`). A loop with a `BI` line is `floop_leaves` with
`entryOwes`, `roundOwes` at each `back` and `out`, and `exitOwes`; a
call is `entryOwes` and `backOwes`, and what either gives is added to
the path's bounds (`bounds_append`). `enter_bounds_at` is
`enter_bounds` taking the stack from the state the function is
entered in: stated with a hole, the stack was left unknown wherever
nothing after it fixed it.

### Rules, users, mutants

Each rule has a mutant refused by `decide +kernel` in the tamper file
of each kernel of `tests/array` that takes it (`make -C tests/array
tamper`); the held-out directory has no tamper file.

| rule | `tests/array` | held out | mutants in the four tamper files |
|---|---|---|---|
| `fsegOk` | all four | all four | 17, 13, 12, 16 |
| `withinOk` | all four | all four | 5, 4, 4, 4 |
| `entryOwes` | all four | all four | 6, 4, 3, 4 |
| `roundOwes` | all four | all four | 4, 3, 2, 3 |
| `exitOwes` | all four | all four | 3, 3, 3, 3 |
| `backOwes` | `sortUnique`, `batchInv` | all four | 4, 3 |
| `areadOk` | `sortUnique` | `sort`, `queries` | 2 |
| `readOk` | `runMax` (no longer `sortUnique`) | | 1 |

`areadOk` has one user, the sort's `shift`, three times over: the
held-out sort is the same function and `queries` holds it. The rule
of two unrelated users is not met for it.

The reasons, by who takes one (the facts of the eight):

| `Why` | taken by |
|---|---|
| `known`, `below`, `num`, `turns`, `subUp`, `made`, `long` | all eight |
| `subDown` | `batchInv`, `m31BatchInv`, `cm31BatchInv` |
| `flip`, `neither`, `pick` | the sort alone (`sortUnique`, `sort`, `queries`) |
| `addUp`, `mulUp`, `shrUp` | `layer` alone |

Taken out, with no user in the eight: `equal`, `some`, `addDown`,
`mulDown`, `shrDown`, `both`. Kept with one user: `flip`, `neither`
and `pick` are what the stop's OR and the choices on it need, and
`addUp`, `mulUp` and `shrUp` what `layer`'s `2i + 1 < 2n` needs; the
verifier's Merkle layer is the second user they wait for.

### Measures

`evmrun diff` against each baseline, the mean over the file's calls;
every call agrees, and `evmrun cost` holds each to its model. "Before"
is the artifact of the first part, every access tested, measured
again by the same command.

| `tests/array` | baseline | before, bytes | now, bytes | before, gas | now, gas | now of baseline |
|---|---|---|---|---|---|---|
| `sortUnique`, `sort.txt` | 34,744 | 583 | 548 | 17,446 | 13,517 | 0.389 |
| `sortUnique`, `words.txt` | 28,396 | | | 13,849 | 10,806 | 0.381 |
| `layer` | 5,918 | 252 | 227 | 2,358 | 1,795 | 0.303 |
| `batchInv` | 45,591 | 509 | 495 | 29,485 | 28,984 | 0.636 |
| `runMax`, `words.txt` | 5,134 | 244 | 234 | 2,199 | 1,877 | 0.366 |
| `runMax`, `sort.txt` | 6,745 | | | 2,934 | 2,533 | 0.376 |

A turn of `layer`'s loop of pairs is 161 in the model, from 220, and
of its loop of copies 71, from 99 (`layer.gas`, which `evmrun cost`
holds every call to).

| held out | baseline | before, bytes | now, bytes | before, gas | now, gas | now of baseline |
|---|---|---|---|---|---|---|
| `sortQueries`, `sort.txt` (`SortOnly`) | 32,541 | 583 | 548 | 17,446 | 13,517 | 0.415 |
| `sortQueries`, `words.txt` | 26,095 | | | 13,849 | 10,806 | 0.414 |
| `m31BatchInv`, `m31.txt` | 3,704 | 686 | 648 | 4,369 | 3,354 | 0.906 |
| `m31BatchInv`, `words.txt` | 2,885 | | | 3,306 | 2,434 | 0.844 |
| **`cm31BatchInv`, `cm31.txt`** | 5,952 | 1,039 | 1,009 | 7,649 | **6,661** | **1.119** |
| `cm31BatchInv`, `words.txt` | 4,339 | | | 5,085 | 4,241 | 0.977 |
| `queries`, 19 (`SampleOnly`) | 59,436 | 815 | 784 | 32,172 | 25,786 | 0.434 |
| `queries`, 22 | 75,142 | | | 39,939 | 31,677 | 0.422 |
| `queries`, 31 | 131,166 | | | 67,353 | 52,315 | 0.399 |
| `queries`, 1 to 40 | 76,662 | | | 39,998 | 31,387 | 0.409 |

The sort against the code by hand with no test (`mid.pl`, `evmrun
stretches` cut after the copy's last CALLDATALOAD and after the
KECCAK256, 200 calls each; a shift is `edge.txt`'s 31 words in
reverse less in order, over 465):

| | bar | by hand, no test | before | now | |
|---|---|---|---|---|---|
| **19 words, the sort and the positions alone** | 21,546 | 19,587 | 28,691 | **22,024** | **loses by 478** |
| 22 words, the same | | 24,754 | 35,992 | 27,435 | |
| 31 words, the same | 47,966 | 43,605 | 62,408 | 46,839 | met |
| a shift | 134 | 122.6 | 161.4 | 114.5 | met (121 a turn in the model) |
| 31 words in order, a call | | 16,633 | 26,613 | 21,718 | |

The bar at 19 words is lost. A shift is cheaper than by hand; what
loses is the rest of an outer turn, 164 gas more than by hand over
the 31 words in order, and it weighs most where the shifts are few.
At 19 words, a call (`evmrun split`, against by hand): computing
7,081 against 6,089, copies needed 6,747 against 6,160, SWAP and POP
2,765 against 2,060, branches and loops 6,441 against 6,611, calls
456 against none. Three accesses of the sort still test their index.

`cm31BatchInv` still loses to its baseline, by 709. One access of it
is tested, so the tests are not what is left (`evmrun split`, ours
against the baseline's): computing 2,766 against 2,346, copies needed
2,183 against 1,850, SWAP and POP 1,200 against 806, branches and
loops 462 against 830, calls 48 against 120. It computes more and
moves more on the stack; its branches are fewer.

### The optimizer's time

`queries`: 420 s before this part (`3864048`, built in a worktree of
its own), 498 s now, a process of 2,154 MB and of 1,921 MB; before
the dead lengths were dropped first it had not ended after 25
minutes. `sortUnique` is 129 to 176 s as other runs go beside it
(128 s with the stop left whole, by a switch since removed; the
first cut of the split, with the memory operations still on every
way, 335 s).

### What the theorems do not say

- As before: each `run` is of the code against the kernel read from
  the function, for every call; that KECCAK256 is the model's is
  checked by runs alone, and nothing is said of gas.
- The bounds are the optimizer's guess and the checker's proof: a
  bound the optimizer misses costs a test, never a wrong theorem,
  and what it finds beyond the shapes above is nothing.
- That memory is touched in the source's order where an access moved
  to a side is the optimizer's care and the checker's proof for each
  artifact; no rule says it of the layout in general.

### Not done

- A read under a choice's OR, a store under a choice with no stop,
  `pos.set! u`: tested, as said above.
- An access with no test in the last stretch of a kernel (`alastOk`
  has no form given bounds); none of the eight has one.
- The rest of an outer turn of the sort, and `cm31BatchInv`'s
  arithmetic: neither is a matter of bounds.
- A tamper file for the held-out directory.

### Runs

Each under the watch (8 GB a process, 12 GB together, three threads
of Lean), a process's peak and the group's. None was ended by the
watch. Those stopped or failed come first.

| run | end | seconds | process, MB | group, MB |
|---|---|---|---|---|
| `adder` on `sort-unique`, five times, not watched | stopped by hand at 100 to 130 s, taken for a search with no end; it is what the layout takes | | 2,267 | |
| `adder` on seven, four at a time | `queries` stopped by hand at 25 minutes, the six others ended | 1,503 | 2,294 | 6,127 |
| `adder` on four, five dead copies dropped first | `queries` stopped by hand at 10 minutes, the three others ended | 604 | 2,060 | 4,291 |
| `adder` on `queries`, once on a binary a failed build had left | stopped by hand | | | |
| `make -C tests/array check` | exit 2: `sortUnique` no longer takes `readOk`, and its tamper line asked for a mutant of it | 10 | 1,722 | 4,752 |
| `make rerun`, four at a time | exit 2: it holds the artifacts to the last commit, and the four of `tests/array` were not committed yet; nothing else differed | 678 | 2,206 | 3,586 |
| `adder` on `queries` at `3864048` | 0 | 420 | 2,154 | 2,154 |
| `adder` on four, the rule as it is | 0 | 498 | 1,921 | 3,096 |
| `adder` on the eight in place, four at a time | 0 | 494 | 1,941 | 4,960 |
| `make lean` | 0 | 16 | 1,217 | 1,673 |
| `tests/array` and the held-out arrays, proofs and check | 0 | 96 | 1,704 | 4,686 |
| `make check`, two at a time | 0 | 342 | 2,785 | 3,542 |
| `make heldout` | 0 | 53 | 116 | 125 |
| `make -C tests/array check`, after the rerun | 0: nothing the tamper reads had changed | 12 | 11 | 13 |


## Step c-4a: a loop that copies the call's data, as one CALLDATACOPY, 2026-12-11

The first piece of c-4, cut from the rest (`memKept` wider is c-4b).
A loop that fills a new array with `n` words of the call's data, one
after another (`for i in [0:n] do a := a.set! i (cd (off + 32 * i))`),
is one node of the copy the optimizer lowers and one CALLDATACOPY of
the code. No source and no statement changed; `Lang.lean`,
`Plain.lean` and `Evm.lean` are as they were (`cdcopy` and `copyData`
were in the model already).

It is not the `ccopy` of the design above, which makes a region of
`data` read word by word for `examples/sphincs`' siblings. The region
here is an array's: what the copy leaves is the array the loop left,
so every rule for arrays reads it and nothing else is new.

### The node (`Kernel.lean`)

`acopy a off`: an array as long as array `a`, entry `i` the word of
the call's data at `(off + 32 * i % W) % W`, which is to the letter
what the source's turn `i` reads. It is a node of the kernel of the
lower check alone: a source never has one, and a final theorem states
the function with its loop.

### One CALLDATACOPY over a region (`Check.lean`, `Region.lean`)

`Check.lean` gained two arms and a line of its comment; no line of it
changed or went (`git diff` has no `-` line):

- `carr`, `.cdcopy`: the stack is a region's start, a literal `o` and
  32 times a node `x` (`.off x`), the witness names `r`. Where `r` is
  `acopy a' on`, the region holds `a'` as the last thing written to
  it, `on` is the number `o`, below 2^32, and `x` is how long `a'` is
  (`lenNode`), the region holds `r`. The rule of `cbytes` for a
  CALLDATACOPY (a literal length of 32 bytes or fewer) refuses this
  stack, so the arm is reached only where that one fails (`astep`).
- `aroot`: an `acopy` has the root of the array it is as long as, so
  that `lenIs`, `lenNode`, `sameLen` and the bounds' `.long` and
  `.made` see through one to its `anew`. This is the second arm, and
  it is in a function the rules before this step read: it adds a case
  to what they accept (an array that is an `acopy`), none of which a
  kernel could have had before.

`Region.lean`: `ccopy_ok`, that the model's `copyData` over the region
is the array `acopy` is (each word by `bytesAt`, which reads zeros past
the data's end as a word read there does), that the region's bounds
stand and that memory outside it is as it was; `carr_next` has the
case, `aroot_len` the arm.

### A loop read as the copy (`RefineArr.lean`)

The certificate was a list, the arrays each body leaves as they were;
it is now `Keeps`: that list, the bodies that copy with the offset of
each (`copies`), and a `level`. `copyOk` is the fourth way a source
node passes: `.loop b cnt [x] [a] (.arr 0)` against the copy's `acopy
a' on`, where the certificate says body `b` copies from `o`, the map
sends `cnt` and `x` to one node `n'`, a word of the call (`isWordNode`),
and `a` to `a'`, which is `anew n' z`, and `on` is the number `o`.
`copyOkB` is what a body said to copy must be (`copyBodyOk`): one word
and one array of state, nothing asked and no stop, the word kept and
the entry at `word 0 - word 1` set to the data's word at `o + 32 *` that
place. `copy_turn`, `copy_turns`, `copy_all` and `copy_sound` carry it:
`m` turns from an array of `m` entries leave `copied cd o m`.

`level` is there because what the loops are (`LoopsKeep`) is built a
body at a time: body `b` is checked against the bodies before it
(`K.upTo b`), and a loop is read as a copy only by a body below the
level (`copyAt`). Without it the claim about a body not yet defined
is false of `noLoops`.

No bound is asked in the upper check: past the array's end the source
sets nothing and `acopy` has no entry.

### The optimizer

`arrays::copies`, run on the kernel's copy after it is put in order:
an `ALoop(l, 0)` whose loop has the count as its one word and a new
array of that count as its one array, the count a word of the call,
no other result read, and a body `copier` accepts (the shape
`copyBodyOk` asks) becomes `Num(o)` and `ACopy(array, o)`. The body
stays in the list, with no code: the upper check still reads it.
`flatten` lays an `ACopy` as `CdCopy(off, 32 * count, base)`, which
`codegen` emits as the three words and CALLDATACOPY, then the base
under a new name as after a store, so whatever reads the array comes
after. `bounds.rs` follows an `ACopy` to its root as `aroot` does.

**One is left a loop** where the bytes its array takes are asked for
before a loop has taken the array: by the array made next, which lies
where it ends, or by a hash of it. The checker has 32 times a length
as a size (`.size`) only of a length a loop leaves (`.len`); 32 times
a node is an offset (`.off`), which `cplus` adds to a start as an
entry's address and not as the next region's start. Before this step
every array went through its copy loop first, so the case did not
arise. `layer`, `m31BatchInv` and `cm31BatchInv` make their second
array straight after the first is filled and keep their loops; their
code is the same byte for byte. What it would take is in "Not done".

**The cost model.** A CALLDATACOPY into an array is 3 in the model,
the 3 a word being the call's, like the 6 a word of a hash over an
array: `<name>.gas` says `copy <offset>` for each (in a code that
keeps arrays every CALLDATACOPY is one; a hash of two words a bit puts
in order is not laid out there), and `evmrun diff` and `cost` count
the instruction there at 3. What it pays for memory is taken out as
of every step.

### `GenArr`

`copy r` in the facts is the witness of the CALLDATACOPY. `jobOf`
reads the certificate's `copies` off the copy's bodies (a body with a
number `o` for which `copyBodyOk` holds), each body's check is stated
against `keeps.upTo b`, and `upCopy<b>` is `copyOkB` of each. The
loop's body has no code and needs none: nothing of the plan names it.

### Rules, users, mutants

| rule | users | mutants refused (`make tamper`, each again by Lean's kernel) |
|---|---|---|
| `ccopy` (`carr`'s `.cdcopy`) | `sortUnique`, `runMax`; `RegionTest.lean` (`copyRun`, and four runs refused: an offset 32 past, the length of another node, a place that is no region's start, a read of the array before the copy); held-out `sortQueries`, `sortUnique`'s function | the witness the next node; the offset 32 past; 32 times another node; an entry's address for the start; the region holding another array |
| `copyOk` | `sortUnique`, `runMax`; `RefineArrTest.lean` (`copiedOnce`, ten copies refused) | the array or the count sent to another node; the offset 32 past; a body at or above the level; a body the certificate does not say copies |
| `copyOkB` | every body of the four (one that copies in `sortUnique`, `layer`, `runMax`) | a body that copies said to copy from 32 past; a body that does not said to |
| `aroot` through `acopy` | `sortUnique`, `runMax`: the length of the copy where a loop takes it, and the bounds of what reads it after | none of its own |

`sortUnique` and `runMax` are two functions written apart, but the
copy loop in each is the same four lines. `layer`'s body is one that
copies and its loop is not read as one.

### Measures

`evmrun diff` against each baseline, the mean over the file's calls;
every call agrees, and `evmrun cost` holds each to its model. "Before"
is the artifact of c-3b (`f1a841a`), measured again by the same
command.

| `tests/array` | baseline | before, bytes | now, bytes | before, gas | now, gas | now of baseline |
|---|---|---|---|---|---|---|
| `sortUnique`, `sort.txt` | 34,744 | 548 | 487 | 13,517 | 12,674 | 0.365 |
| `sortUnique`, `words.txt` | 28,396 | | | 10,806 | 10,102 | 0.356 |
| `runMax`, `words.txt` | 5,134 | 234 | 172 | 1,877 | 1,170 | 0.228 |
| `runMax`, `sort.txt` | 6,745 | | | 2,533 | 1,687 | 0.250 |
| `layer`, its loop kept | 5,918 | 227 | 227 | 1,795 | 1,795 | 0.303 |
| `batchInv`, which has no such loop | 45,591 | 495 | 495 | 28,984 | 28,984 | 0.636 |

| held out | baseline | before, bytes | now, bytes | before, gas | now, gas | now of baseline |
|---|---|---|---|---|---|---|
| `sortQueries`, `sort.txt` (`SortOnly`) | 32,541 | 548 | 487 | 13,517 | 12,674 | 0.389 |
| `sortQueries`, `words.txt` | 26,095 | | | 10,806 | 10,102 | 0.387 |
| `m31BatchInv`, `m31.txt`, its loop kept | 3,704 | 648 | 648 | 3,354 | 3,354 | 0.906 |
| **`cm31BatchInv`, `cm31.txt`, its loop kept** | 5,952 | 1,009 | 1,009 | 6,661 | **6,661** | **1.119** |
| `queries`, 19, which has no such loop | 59,436 | 784 | 784 | 25,786 | 25,786 | 0.434 |

The four whose code is the same were rebuilt and compared byte for
byte (`cmp`), `m31BatchInv`, `cm31BatchInv` and `queries` among them.
No path is dearer. The model's costlier path is 932 from 1,026 for
`sortUnique` and 359 from 456 for `runMax`; the copy loop's turn was
71 in the model.

The sort in stretches (`evmrun stretches`, 200 calls each of
`/tmp/adder-dx/sort/n19.txt`, `n22.txt`, `n31.txt`; cut after the
copy, the count's-plus-two-th CALLDATALOAD before and the CALLDATACOPY
now, and after the KECCAK256):

| | bar | before | now | |
|---|---|---|---|---|
| 19 words, up to the copy's end | | 1,446 | 173 | 67 a word less |
| **19 words, the sort and the positions alone** | 21,546 | 22,024 | **21,982** | **loses by 436** |
| 19 words, a call | | 23,492 | 22,177 | |
| 22 words, up to the copy's end | | 1,669 | 192 | |
| 22 words, the sort and the positions alone | | 27,435 | 27,393 | |
| 22 words, a call | | 29,126 | 27,607 | |
| 31 words, up to the copy's end | | 2,336 | 247 | |
| 31 words, the sort and the positions alone | 47,966 | 46,839 | 46,797 | met |
| 31 words, a call | | 49,197 | 47,066 | |

The stretch up to the copy's end holds the entry and the requirement
too. The sort itself is 42 less, the layout around it having moved;
the bar at 19 words is still lost, and not by the copy.

The optimizer's time: `sort-unique` 122 s beside three others (129 to
176 s before), `run-max` 15 s, `queries` 335 s (498 s); a process of
2,332 MB at most.

### What the theorems do not say

- As before: each `run` is of the code against the kernel read from
  the function, for every call; that KECCAK256 is the model's is
  checked by runs alone, and nothing is said of gas, the 3 a word of a
  copy included.
- That CALLDATACOPY on a real chain is the model's `copyData` (the
  data's bytes in order, zeros past its end) is the model's to say and
  is held to revm by the runs of `diff` alone.
- `ccopy` is stated of an offset that is a literal below 2^32 and of a
  copy over all of a region just made: nothing is proved of a copy
  into part of an array or from a computed offset, and none is laid
  out.
- `copyOk` reads one shape of body. A loop that copies written
  otherwise (a stride that is not 32, an index that is not the place,
  a second word of state) stays a loop, at no cost to any theorem.

### Not done

- **A copy whose array the next is laid after** (`layer`,
  `m31BatchInv`, `cm31BatchInv`). It needs `carr`'s rule for SHL by 5
  to give a size, not an offset, of a node that is how long the array
  named is (`lenIs` already says when), where today it gives one only
  of a length a loop left. That widens a rule that exists, which this
  step was not to do; it is the same gap that refuses two arrays made
  one after the other with no loop between. Estimated, not measured:
  `layer`'s loop of copies is 71 a turn in the model against 3 a word.
- The `ccopy` of the c-4 design, a region of the call's data read in
  place, and `memKept` wider (c-4b).
- A tamper file for the held-out directory.
- A test of `evmrun`'s own for the `copy` line: `make cost` of
  `tests/array` is what holds it.

### Runs

Each under the watch (8 GB a process, 12 GB together, three threads
of Lean), a process's peak and the group's. None was ended by the
watch. Those that failed come first.

| run | end | seconds | process, MB | group, MB |
|---|---|---|---|---|
| `lake build`, `acopy` added to `Kernel.lean` | exit 2: the cases of the new node missing in `KernelProps.lean` | 5 | 452 | 519 |
| `make lean`, `ccopy` and the copy rule | exit 2: `RefineArrTest.lean` still gave the certificate as a list | 32 | 2,139 | 2,516 |
| `make lean`, the tests by hand | exit 2: `GenArr.lean` the same | 3 | 723 | 1,298 |
| `tests/array`, proofs and check with the new certificate | exit 2: the generated `loops_same` did not unify `keeps` with `K.upTo` | 11 | 1,634 | 4,437 |
| `lake build`, the node's cases | 0 | 51 | 1,938 | 2,942 |
| `make lean`, the generator | 0 | 6 | 1,251 | 1,314 |
| `tests/array`, proofs and check, the code of c-3b | 0 | 32 | 1,643 | 4,977 |
| the held-out arrays, the same | 0 | 24 | 1,721 | 4,699 |
| `adder` on `run-max`, to scratch | 0 | 15 | 580 | 580 |
| `run-max`, code, Lean file and its build | 0 | 19 | 1,551 | 1,612 |
| `make -C tests/array regen` | 0 | 279 | 2,318 | 2,323 |
| `make lean`, the mutants | 0 | 10 | 1,229 | 1,301 |
| `make -C tests/array check` | 0 | 28 | 1,999 | 2,063 |
| `adder` on the four held out, side by side | 0 | 335 | 2,332 | 4,985 |
| the held-out arrays, proofs, `diff` and `cost` | 0 | 29 | 1,986 | 5,158 |
| `make -C tests/array proofs`, the final generator | 0 | 8 | 1,285 | 1,344 |
| `make check`, two at a time | 0 | 593 | 3,039 | 7,473 |
| `tests/array`, proofs and build, the code of c-3b with the final library (the first commit's files) | 0 | 15 | 1,546 | 3,090 |
| `make -C tests/array check`, the final files back | 0 | 13 | 2,051 | 3,212 |
| `make rerun`, four at a time, after the artifacts' commit | 0: every artifact is rebuilt byte for byte | 459 | 2,330 | 5,443 |
| `make heldout` | 0 | 159 | 3,033 | 3,113 |

`make check` took 593 s where the last took 342: the library was
rebuilt whole under it, `Kernel.lean` having changed.

## Step c-4a-2: the size of an array no loop has taken, 2026-12-11

What c-4a left a loop: a copy whose array the next is laid after.
The rule for SHL by 5 is widened, by leave given for it, and the
optimizer's limit is gone. No source and no statement changed;
`Lang.lean`, `Plain.lean` and `Evm.lean` are as they were.

### The rule (`Check.lean`, `Region.lean`)

`carr`, `.shl` by 5, of a word that is neither a literal nor a length
a loop left (`.len`): where the witness names an array the word is
how long (`lenIs`: the array's root is an `anew` of a node the word
is exactly), the result is that array's size, `.size a`; else, as
before, where the witness names the node the word is, an offset,
`.off a`. The arm for `.len` is as it was. A witness that passed
before passes as before: it named a word's node, whose root is itself
and no `anew`, so `lenIs` is false of it. `carr_next`'s case is
`lenIs_sound`, which was there.

A second change, not in what was asked and needed for it: the arm of
c-4a for a CALLDATACOPY took its length as `.off x` only. Laid once,
32 times the count is both the copy's length and what the next
array's start adds, and one instruction has one tag: it must be the
size for `cplus` to give the next region's start. So the arm has a
second pattern, the length a size of an array as long as the region's
(`sameLen`), and `ccopy_ok` takes the length as a number with what it
equals, for either. The first pattern is as it was, and `sortUnique`
and `runMax`, whose copy's length is asked for once, are the same to
the byte of their facts.

`Check.lean` in this step: one arm of `.shl` rewritten as above, one
pattern added to `.cdcopy`, two comments.

### The optimizer and `GenArr`

`arrays::copies` reads every such loop as a copy. `flatten` tells the
checker the shift is the array's size where the next array or a hash
asks for it (`sized`), over what the copy said of it. `GenArr` names
the path (`csize`) and makes its mutants where a stretch takes it.

### Rules, users, mutants

| rule | users | mutants refused |
|---|---|---|
| `.shl` of a node as a size (`csize`) | `layer`; `RegionTest.lean` (`copyRunSized`, two refused: a node that is no array, an array made as long as another node); held-out `m31BatchInv`, `cm31BatchInv` | another array, made as long as another node, named; a shift by 4 |
| `ccopy` of a size | the same | the witness the next node; the offset 32 past; the size of an array of another length |
| `copyOk` | now `layer` too | as in c-4a |

Under `tests/` the widened shift has one function, `layer`, and the
test by hand.

### Measures

`evmrun diff`, the mean over the file's calls; every call agrees and
`evmrun cost` holds each to its model. "Before" is c-4a's artifact.

| | baseline | before, bytes | now, bytes | before, gas | now, gas | now of baseline |
|---|---|---|---|---|---|---|
| `layer`, `words.txt` | 5,918 | 227 | 162 | 1,795 | 1,082 | 0.183 |
| held out `m31BatchInv`, `m31.txt` | 3,704 | 648 | 583 | 3,354 | 2,778 | 0.750 |
| `m31BatchInv`, `m31-zero.txt` (reverts) | 1,245 | | | 816 | 546 | 0.438 |
| `m31BatchInv`, `words.txt` | 2,885 | | | 2,434 | 1,721 | 0.597 |
| **held out `cm31BatchInv`, `cm31.txt`** | 5,952 | 1,009 | 943 | 6,661 | **6,082** | **1.022, loses by 130** |
| `cm31BatchInv`, `cm31-zero.txt` (reverts) | 1,700 | | | 1,309 | 1,036 | 0.609 |
| `cm31BatchInv`, `words.txt` | 4,339 | | | 4,241 | 3,525 | 0.812 |

`sortUnique`, `batchInv`, `runMax`, held-out `sortQueries` and
`queries` were rebuilt and are the same byte for byte, code and facts
(`cmp`, `git status`). No path is dearer. The model's costlier path:
`layer` 369 from 472, `m31BatchInv` 1,198 from 1,301, `cm31BatchInv`
2,613 from 2,719.

`cm31BatchInv` still loses on the inputs that run its inversion, by
130 where it lost by 709; what is left is what c-3b's record says of
it, its arithmetic and its moves on the stack, not the copy.

### What the theorems do not say

As in c-4a. And: that the size of an array no loop has taken is right
rests on the array's root being an `anew` of the node shifted; an
array whose length is known otherwise (a parameter of a body) has its
size as before, from a length a loop left.

### Not done

- A kernel under `tests/` with two arrays made one after the other
  and no copy between: the rule now takes it, and nothing here builds
  one.
- The `ccopy` of the c-4 design and `memKept` wider (c-4b); a tamper
  file for the held-out directory.

### Runs

Each under the watch (8 GB a process, 12 GB together, three threads
of Lean). None was ended by the watch. The one that failed first.

| run | end | seconds | process, MB | group, MB |
|---|---|---|---|---|
| `make lean`, the test by hand | exit 2: a refusal's witness had a word too many, so the check ran past the SHL | 1 | 658 | 721 |
| `make lean`, the rule and its proof | 0 | 41 | 2,167 | 2,556 |
| `layer`, code, Lean file and its build | 0 | 21 | 1,650 | 1,711 |
| `make lean`, the mutants | 0 | 5 | 675 | 738 |
| `make lean`, the test by hand, again | 0 | 3 | 645 | 709 |
| `adder` on the eight in place, four at a time | 0 | 461 | 2,311 | 4,548 |
| `tests/array` and the held-out arrays: proofs, check, `diff`, `cost` | 0 | 55 | 2,017 | 4,864 |
| `make check`, two at a time | 0 | 580 | 3,002 | 7,449 |
| `make rerun`, four at a time, after the artifacts' commit | 0: every artifact is rebuilt byte for byte | 439 | 2,273 | 4,727 |
| `make heldout` | 0 | 165 | 3,034 | 3,101 |
