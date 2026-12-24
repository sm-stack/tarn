# Control flow and proof composition

The compiler hands Lean a plan describing where execution can go.
The plan is evidence to check. Its labels do not define the behavior
of the bytecode. [Evm](../../formal/Tarn/Evm.lean) determines the next
machine, and the proof must account for each reachable successor.
`Evm` is the checker's machine. [Proof/Machine](../../formal/Tarn/Proof/Machine.lean)
takes the finished proof to [Machine](../../formal/Tarn/Machine.lean), which
the final theorem names.

## Reading a plan

Read the selected runtime and its plan together. A program counter is
a byte offset. A segment length used by the checker counts steps.
A PUSH immediate occupies bytes without introducing extra steps.

| Boundary | Main obligation | Rule |
| --- | --- | --- |
| Straight segment | The instructions produce the next state | `seg_sound` |
| Binary fork | Both successors follow the tested word | `forkVal_sound` |
| Value join | The selected arm represents the choice | `choose_sound` |
| Computed jump | Every possible destination is covered | `ways_sound` |
| Counted loop | One turn restores the invariant | `loop_sound` |
| Early exit | Each path continues, leaves or fails correctly | `loop_leaves` |
| Local call | The function returns to this continuation | `call_to` |
| Preserved memory | The enclosed code respects its write region | `aside_to` |
| Normal end | The output agrees with the requested nodes | `last_sound` |
| Failure | The correct payload reaches REVERT | `revert_sound` |

The executable tests are in [Check](../../formal/Tarn/Check.lean)
and supporting modules. [Sound](../../formal/Tarn/Proof/Sound.lean) relates
the results of these tests to concrete steps.

## Segment boundaries

A checker state names the program counter, stack tags and remembered
memory. Tags refer to nodes in a particular evaluation environment.
The same index can mean a different value in a loop or callee.

A proof starts with a valid code table and graph. For a segment it
establishes the following implication.

1. Assume the concrete machine satisfies the start state.
2. Check each instruction and the witness entries it consumes.
3. Obtain a machine satisfying the end state.
4. Apply the result already proved from that state.

This order lets a generator prove a suffix once. Multiple incoming
paths can use that proof when each reaches its precondition.
The segment boundary does not insert an EVM instruction.

A continuation can also describe a set of machines closed under a
backward step. `Back` expresses that property. The `_to` rules take
such a continuation, so a function can stop its local argument at a
return jump and a loop can stop at its next header.

## Branches and joins

A JUMPI consumes the destination and test. The zero case falls through.
For a taken branch the target must be a valid destination.
A fork proof links the machine test to the intended graph node.

The branches can compute different values. At a join, the proof uses
the known test result to turn the value on each path into the same
`ite` tag. The next segment can then read it without knowing the path.
Several choices can share one test, each with its own pair of arms.

The stack must meet the continuation's order on both paths.
Memory needs only the facts the continuation uses. A store on one
path cannot justify a later load on both. The generator can retain
common writes and discard other knowledge at the join.

A terminating branch has no obligation to restore the other branch's
stack. Its obligation is the terminal outcome. This distinction matters
for early returns, error handling and loops that exit inside a turn.

A chain of equalities on one selector can use a computed jump.
The proof checks how the index maps to each target, including values
outside the named cases. Sharing a destination does not remove the
need to cover its incoming selector values.
See [layout](layout.md) for table placement.

## Requirements and error order

A sequence of requirements records the conditions for success.
The first failing condition determines the revert data.
The optimizer can rearrange computations while preserving that order
on every path. Reordering two checks that fail with distinct payloads
can change the answer for an input failing both.

`Held` describes requirements that succeed. `FailsAt` identifies a
failure after the necessary preceding successes. The generator can
establish the final result from the successful branch with `last_held`
or discharge the failing branch through `revert_at`.

Failure data is observable even when a caller ignores it.
Check empty data, a selector alone and encoded error arguments.
A halt in revm is a different test result from an expected revert.

Precompile status is a control dependency. The default failure path
must revert. An explicit `Precompiles.tryWord` can select a fallback.
Even if the output is discarded, an extra call on an unrelated route
can change behavior or exhaust gas. See [language](language.md).

## Dispatch

There are two useful places to look for a selector comparison.

- A graph contract can list kernels introduced by `X` records.
  [Dispatch](../../formal/Tarn/Proof/Dispatch.lean) relates a hit or miss
  to the corresponding entry. `empty_transfer` changes node environments
  where the state has no stack or memory requirements.
- A high-level project can use a generated Lean wrapper. Its selector,
  value and head checks are part of the function being compiled.
  `tarn audit --summary` shows that function and the methods it reaches.

For a wrapper, follow the route through argument checks and decoding
before reviewing its body. Follow its result through the encoder.
A theorem about the body alone would omit both boundaries.

## A counted loop

[Loop](../../formal/Tarn/Proof/Loop.lean) uses a separate node environment for
the turn. For state width `k` the first `k` parameters are components.
Parameter `k` is the exact remaining count. The count can be a computed
word, such as a length loaded from a dynamic calldata offset.

1. `entry_transfer` relates the initial values and count to the body.
2. The header tests the count. Zero reaches the exit immediately.
3. For `r + 1` remaining turns the body computes the next state.
4. `step_transfer` justifies the next header with counter `r`.
5. Induction covers every initial count.
6. `exit_transfer` interprets the results in the enclosing graph.

The code can place the test after the body with an initial jump to it.
The invariant belongs to the test in either layout. The cost of one
turn and the cost of reaching a zero-trip exit can differ.

The head records the location of each component. A permutation of the
stack is legal if entry, back edge and exit agree about it.
Values outside the turn can be hidden underneath the active stack.
Memory that must survive needs its own preservation proof.

## Break and throw

For a body with effects, the semantic inputs include its next values,
ordered requirements and optional stop node. `loop_leaves` accounts
for three continuations in a positive-count turn.

| Outcome | What the path must establish |
| --- | --- |
| Continue | Requirements hold, stop is false, next header is valid |
| Break | Requirements hold, stop is true, exit reflects the completed updates |
| Throw | The first failed requirement supplies the observed data |

A path records known test results in `K`. `signOf` determines zero or
nonzero where the available facts suffice. `under` can select the arm of
a choice already settled on this path. Unknown information cannot be
treated as evidence for either side.

- `knowsOk` checks a proposed fact against that knowledge.
- `readOk` checks a change of view under the path's assumptions.
- `goesOk` accepts an absent stop or a stop known to be false.
- `leaveOk` checks the exit PC, component tags, preserved literal
  memory and a stop known to be true.
- `leave_transfer` establishes the exit state after this turn.
- `revert_in` handles an actual failing instruction sequence.

A break after an assignment includes the update. A break before that
assignment preserves the previous component. A continue path must
restore the invariant even if another branch always exits early.

## Tables and arrays

A `pick` reads a constant table using the remaining count.
The masked index bounds the lookup. The checker follows the index
calculation and the memory read, including the copied table contents.
The entry proof establishes the table before a turn can use it.

Array loops carry a relation between live regions and logical arrays.
[ArrLoop](../../formal/Tarn/Proof/ArrLoop.lean) supplies the corresponding
loop rules. A read after a branch must see the selected array and its
length. [ArrayJoin](../../formal/Tarn/Surface/ArrayJoin.lean) handles a choice
that also changes payload length.

When a turn calls a helper, review the hidden stack, scratch cursor
and regions live after the call. [Calls](calls.md) describes local
return jumps and remote endpoints. The callee's own invariant cannot
overwrite the caller's evidence.

## Terminal outcomes

The selected exit determines which success proof applies.
Fixed words, a counted prefix and a dynamic response have different
encoding obligations. A dynamic response can include copying and
padding after the last ordinary computation.

`Runs.unique` (`EVM.Runs.once` on `Machine`) identifies the outcome of two runs with the same call
and bytes. This permits comparison of two source representations when
both have proofs about identical code. Byte equality alone establishes
no source equation without the proofs.

## Regression cases

See [tests/control](../../tests/control) for grouped choices, calls and
tables. [tests/do](../../tests/do) exercises assignments, early exits
and failures. [tests/array](../../tests/array) exercises region changes.
Keep both a passing path and a mutant for the boundary being changed.

When a plan fails, locate the first disagreeing state and compare its
PC, live slots, memory and facts with the actual predecessor.
A later failure at the output can originate in an incorrect join.
Keep the source and requirement order fixed while reducing the case.
See [testing](testing.md) for separating layout and proof failures.
