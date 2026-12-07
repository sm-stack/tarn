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
