# Bytecode layout

The optimizer searches for executable code and a matching witness.
A layout determines instruction order, stack slots, memory ranges,
branch destinations and frame boundaries. Lean checks the chosen
layout against the source. Optimality is outside the theorem.

## Follow an operation

| Step | Implementation | What to inspect |
| --- | --- | --- |
| Parse | [graph.rs](../../src/graph.rs) | Original IDs and dependencies |
| Lower | [lower.rs](../../src/lower.rs) | Operations, uses and bounds |
| Describe words | [words.rs](../../src/words.rs) | Facts relating lowered nodes to the source |
| Schedule | [schedule.rs](../../src/codegen/schedule.rs) | Which operations can move together |
| Arrange | [search.rs](../../src/codegen/search.rs) | Stack states and candidate moves |
| Emit | [structured](../../src/codegen/structured) | Branches, loops, memory and relocations |
| Compete | [optimize.rs](../../src/project/optimize.rs) | Eligible candidates, workload and winning files |

The flat emitter can handle straight-line arithmetic.
Structured code has explicit boundaries where the next stack or
continuation is constrained. A project can also require an array
lowering or a linked bundle.

## Graph order and sharing

Certificates refer to the original source nodes.
A working copy can share equivalent subexpressions, fold constants
and normalize operands of commutative operations.
A shared result can refer to several source positions.

Sharing trades instruction count against live ranges.
If both sides of a branch read a large expression, computing it once
may save gas. If the two reads are separated by a deep stack, keeping
the value live can force additional copies or spills.

Inspect the source order, shared order and first use when a seemingly
irrelevant change affects a layout. A literal used in a single turn
can often be pushed at that use. A repeated wide literal may be worth
keeping on the stack or in a reserved memory slot.

The cost of an instruction includes the necessary operand arrangement.
Counting arithmetic instructions alone misses this difference.

A kernel that keeps arrays has one more copy to choose from. Its proof follows
memory by the nodes that name an array, an index or a length, so equal nodes are
one in it, in the methods without arrays too. A calldata word names nothing there
unless a length, an index, the number of turns or a test of size is made of it.
`Shared::words_apart` has the others as often as the source reads them, so a
method can read its arguments again and need not hold them on the stack. Sums at
once stay off in such a kernel, since `RefineArr.lean` has no rule for them.
The copy is made only where a function reads two words or more again. One more
read frees one place on the stack: that paid in no kernel here, and it had every
layout searched twice.

In `tests/fixtures/control-arrays/unrelated`, `weigh` has no array and `pick` has
one. Execution gas at 200 runs, each build with its proof:

| | `weigh` | `pick` | Runtime |
| --- | ---: | ---: | ---: |
| as in the fixture | 830 to 816 | 717 to 715 | 592 to 589 B |
| every frame kept | 1,389 to 1,103 | 806 to **808** | 718 to 553 B |
| every frame kept, 10,000 runs | 1,389 to 1,103 | 806 to 806 | 718 to 584 B |

The builds that kept every frame had `inline = "never"` in the manifest, a key
that is gone. Their 2 gas are one mask in `pick`: `PUSH0 NOT` for `PUSH32`, 5 gas
for 3 and 31 bytes less, which are 31 gas a call at 200 runs. To set words apart
in the methods without arrays alone would not save them. `pick` reads each word
once, so its nodes are the same in both copies, and each method was a frame of
its own there.

### A name is no place

A stateful source can name a word that only one side of a later fork reads, or
that both do. Its graph then has the word before the fork. Written out at each
use, the same source has it after. A name must not cost gas, so such a frame is
laid out in both orders.

`FGraph::first_use` walks the effects from the first and puts each word where
it is first read. A word that both sides of a fork read, and nothing before it, is
computed once on each side. What came before the fork is never computed again.
Two kinds of words stay beside the effect whose answer they are made of:

- One that is read once. A name is only for a word that is read twice, so no
  name put it there.
- The next index of a loop. The checker wants it before the words that the loop
  starts from.

A word that a loop reads and no turn changes goes before the loop (`steady`). The
test at the head comes right behind the head, so where it is first read is in each
turn: `turns::plan` keeps on the stack only what stands before the head. The word
moves only if every call that returns computes it anyway, for that test or for
what follows the loop as well, so that a loop of no turn computes no more. A word
that the turn alone reads stays in it, and so does one operation of three gas on
words that are on the stack: it saves too little for one more word there. Without
this a test before the loop decided the gas of a turn, since it read the word
first. A frame whose stack has no room for such a word in its turns is laid out once
more with all of them in the turns, as `benchmarks/seaport` is.

`Shared::gather` gives the copies of one word one node in the witness, so the
certificate has it once. A graph where no word stands before a fork that does
not need it has no order by first use, and builds as if there were none. Nor has
a stateless graph, with its loops and arrays: it has no effect to walk from. The
loop of an action is a row of effects and is walked like the rest.

Each order gets a whole search of its own, and `or_first_use` compares the ends.
The form with shorter arithmetic is searched in each order too. Where its checks
could not be laid out in the graph's order, they may be by first use, and then the
build pays for a third search. For Morpho Blue that is the
[longest](../../benchmarks/morpho-blue/README.md#the-three-passes-of-the-search).
In one search the copy that leads after the first stage decides which one the
later stages work on, and that cost `tests/deployer` 41 bytes. Of two copies that are
each dearer in the turn of some loop, the one whose turns cost less together leads
if it is cheaper as well.

The frame by first use is the reference, as the one that its source has without
names. The graph's own order replaces it only where no way through costs more, or
for size where it has fewer bytes and all ways together cost no more.

This is a rule of the search and no proof. A way through an `if` between two
values is priced by its dearer side, so the cheaper one can get dearer unseen.
[tx-gas.md](tx-gas.md) is what holds each path to its figure.

### The place of a word in the witness

When an effect answers, the checker has to know that no word on the stack reads
the answer. It knows this of the nodes before the effect in the witness, and of no
others (`fresh` in [Graph.lean](../../formal/Tarn/Tx/Graph.lean)). A word that both
sides of a fork read is computed before the fork, wherever it stands among the
nodes. If it stands after an effect of one side, Lean refuses the code. Three
things in the optimizer keep to this:

- `FGraph::copied` gives both sides one shift only if it stands before the first
  effect of either. Of the other nodes, only constants and the first word of the
  calldata are shared by two sides without a place before the fork.
- `FGraph::before_forks` moves each word that is computed before a fork to a place
  before the effects of its sides. Both orders pass through it.
- `check_fresh` in [stack.rs](../../src/codegen/structured/stack.rs) refuses a layout
  that still breaks the rule. The search drops it with the reason and goes on with
  the others.

[tests/arms](../../tests/arms/README.md) has the sources that Lean refused before.

### What the search does not repeat

Each arm of a dispatch gets the schedule that is cheapest for it, so the whole
frame is laid out once for each schedule. Two things keep that short:

- The schedules from `LOOPING` on are tried where the frame has a loop, be it in a
  method, the fallback or `receive`. The widest of them is for the arms that have
  one. An arm without a loop has it only up to 64 bytes, so that one method with a
  loop does not make the others pay. `receive` is laid out with the dispatch and
  has no schedule of its own. The 64 is measured on a table of 22 methods with one
  loop. Against no such arm the search took 2% more CPU time with it, 25% more at
  128 bytes and 33% more at 256, for 7, 21 and 26 bytes of code. tests/checked got
  two bytes smaller at 64 and no smaller past it.
- `run_with` in [beam.rs](../../src/codegen/beam.rs) keeps what it found for a run of
  operations and the states it began with. The same run in another layout of the
  frame takes it from there. Its work is counted again, so the limits of the
  search, and with them the bytes, are the same as without it.

### Schedules of an ordered frame

The frame of a contract with a contract with storage keeps the order of what it does, with
storage or without. Each of these is one more schedule beside those that were
there, and a mix of them is taken only where no way that returns gets dearer
(`improves_ways`).

- **A value before its slot** (`Options::ahead`,
  [stores.rs](../../src/codegen/stores.rs)). SSTORE takes the slot from on top of
  the value. Where the source has the slot first, its hash lies under the value
  and a SWAP1 follows. A value that needs neither the slot nor memory is made
  before the words that the slot is hashed from, and copied there if it is read
  again. The schedules with `EITHER` try both orders in each stretch with a write.
- **A dead word stays** (`Options::idle`). The search ranks a stack by what it
  takes to drop its dead words, and so pops the selector at the start of a method
  that does not read it. No frame that ends has to drop one. The two schedules
  with `IDLE` leave that price out.
- **A constant below the forks** (`Options::sink`,
  [sink.rs](../../src/codegen/structured/sink.rs)). A wide constant that is read
  twice lies on the stack. Pushed at the entry it costs every call 3 gas. Here it
  goes to the last fork that leads to all its readers, right before the first of
  them in a method. A second copy, on the other side of a fork, has to be worth
  its bytes: 33 bytes are 6,600 gas at Osaka's price, and 200 runs without a
  PUSH32 save 600 at most. So a constant with readers on both sides of the first
  fork stays at the entry.

The last two are tried after the others (`Round::Late`), from the best mix without
them, so their bytes buy no way that is dearer than there. An ordered frame is laid
out at Osaka's price of a byte first, whatever the project pays for one. A mix of
this round has to be worth its bytes at the price of the project too: in `tests/std` 5
bytes save each method 3 to 9 gas, which pays at 200 gas a byte and not at 1,530.

A copy of the graph is chosen by its frame before that round (`Structured::early`).
A way that gets cheaper in one copy alone would else refuse the other one, which is
better on the rest.

Between the address rounds of a split build `schedules.rs` keeps the schedule of
that frame beside the winner, so a replay compares the copies as the search did.

## Scheduling constraints

The scheduler considers runs of pure operations and, where enabled,
simple memory reads. Each operation carries its own witness.
A candidate must respect producer dependencies.

- A write ends the movable run.
- Calls and control transfers form boundaries.
- An operation with additional results needs its full convention.
- A compound sequence ending in MLOAD does not necessarily represent
  a movable load. The scheduler checks the complete sequence.

A late schedule places a computation nearer its first reader.
For a value needed by a branch, the first reader can be the enclosing
fork. Moving an operation inside a branch requires that no other path
needs its result or effects.

## Stack search

The stack search represents a stack as an ordered list of value names.
Several slots can hold the same value. Two identical stacks reached at
different costs need only the best applicable continuation.

The breadth-first search stores stacks in an append-only buffer, which the next
search uses again. A buffer that each deep search gave back and grew anew took
a build of 1.3 GB to 4.2 GB, on macOS, with 40 MB of it in use.
A hash table indexes states. Traversal order comes from the search,
so table iteration cannot silently choose between tied programs.

A candidate can push an immediate, duplicate a live slot, swap,
consume a final use or drop an unused value.
DUP16 and SWAP16 have different reach. A value below the reachable
prefix can still be live when the current operation needs it.

A last use can consume the original slot. With later reads, the
scheduler must preserve a copy or a way to reconstruct the value.
Look for this distinction when a change adds a DUP followed by a POP.

The preferred end state depends on the boundary.

| Boundary | Required arrangement |
| --- | --- |
| Operation | Inputs in opcode order |
| Branch | Test and target above the surviving prefix |
| Join | A common order for all live results |
| Local call | Arguments and continuation in callee order |
| Back edge | The loop header's exact permutation |
| Return | The requested result representation |

A search can fail within its budget even when some valid ordering
exists. A wider search can expose cheaper arrangements and increase
build cost. Keep gas and search time as separate measurements.

A frame whose stack has no arrangement, or does not reach the layout of a join,
is laid out again before any word goes to memory (`Options::sweep`). There a
stretch starts with no dead word where one would sink below the reach of a
SWAP. A word that lies too deep changes places with the word above it that is
read last, and before a loop the words that its turns read come up over those
that only the code after it reads. Only the arms of the dispatch that failed are
laid out so. The exchanges cost gas in an arm that has a layout without them.

A loop may keep more words than a SWAP reaches (`turns::crowded`). A turn that
reads them all then has no arrangement in any order, and every word through
memory at each stretch and join costs most of the code. `Options::mends` is
tried before that:

- Only a stretch or an exchange without an arrangement goes through memory
  (`Emitter::or_by_memory`). `dug_out` stores just the words above the reach of
  a SWAP and puts the rest in place by SWAPs.
- A turn loads a word of the call at each read (`turns::reload`): 3 gas more
  than a DUP at most, for one place on the stack through every turn. A word that a
  branch tests or a turn carries on stays.
- At the head the words that no turn changes lie below those that it carries
  (`Emitter::steady_below`), so a turn ends with the lower ones in place.

A stack of over 34 words is not treated so, or 51 with `Options::pressure`.
There most of the code would only move words, and a schedule that keeps fewer
words is the better one. A frame without such a loop is laid out as before: a
later schedule may leave all its words on the stack, and a layout through memory
would be taken in its place. [tests/join/turns](../../tests/join/README.md) has a
loop of this kind.

No word waits above the start of a buffer while it is open
([below](#words-kept-across-a-buffer)). `Builder::asides` says which words below the buffer hold nothing that
is read later, and `dug_out` takes those alone. Where they are too few, the
words are put in the order of the loop right before the operation that comes
before the buffer (`Emitter::settle_ahead`), when memory is still free. At the
head only what a SWAP and those slots reach then moves.
[tests/witness](../../tests/witness/README.md) has such a list.

## Spills and scratch

A spill stores a value for later reload. Scratch needed just to
permute a stack has a shorter lifetime than a value live across a
branch. [moves.rs](../../src/codegen/structured/moves.rs) restores
transient words while preserving surviving slots.

At a terminator, operands may already occupy the top of the stack.
Restoring a deep spill can require parking those operands above the
live memory slots. Check the slot limit and final reload order.

In an ordered frame a spilled word does not outlive an effect after which
the checker holds nothing of memory (`Op::forgets`): a call or a creation that
sends bytes of the calldata or an image, or a copy of the code of an account.
It outlives a call that sends words, and still what is read after one goes to
memory only where the stack has no arrangement for it: a load each costs more
than the moves. [beam.rs](../../src/codegen/beam.rs)
leaves on the stack what is read after the next effect that forgets. A layout
that fails for it says how many words those are. Spills lie above
`Lowered::windows`, the words that effects store or read from offset 0, so
that no input or error is overwritten between its words.

### Words kept across a buffer

Bytes of any length go from the base of their buffer upward, so a word that is
read while it is open, or once it opens, has to lie below. Each instruction says
which buffer that is and how many words have room under it (`OpTraits.buffer` and
`opens`, a `Beneath`). The checker sets two conditions:

- From the start of a buffer on it holds nothing at or above the base (`hold` in
  [Buffer](../../formal/Tarn/Tx/Buffer.lean)).
- Where a buffer opens it keeps what it knows of memory only if all of that lies
  below the base (`begin`). One spill above it on the way there loses every word.

So all spills are counted from below the buffers as soon as one leaves room
(`has_room`), and a word that outlives an `Open` asks for a base above every place
that was used before (`Emitter::keep_below`). Most buffers leave none. Then the
places are above them as in a frame without a buffer, and no word is kept across.

The base says nothing about what the source computes: `Flow.eval` does not read
it. So the witness may put a buffer higher. A frame that no schedule lays out is
tried again in this order, until one gives a layout that needs no other base:

1. with the fewest words at a time ([crowded](../../tests/pieces/README.md)),
2. with as many places below each buffer as it takes (`Options::under`),
3. with both.

The second and the third say in `Structured::under` which buffers have to start
where. The optimizer writes that to `<name>.under`, a number for each `Open` in
the order of the graph, and ends with no layout. `roomy` in `TxExport.lean` makes
the graph again with those bases and runs it once more, four times at most.
[Tidying](../../formal/Tarn/Tx/Tidying.lean) moves the numbers that say where the
buffer ends, `tidyOk` compares the result with the source, and the witness has the
bases as `under`. Each word that a buffer starts higher costs 3 gas in a call, and
a PUSH of an offset above 255 a byte. In [crowded](../../tests/pieces/README.md) and
[tests/witness](../../tests/witness/README.md) the layout in place costs less, so a frame
that has one keeps it.

[tests/pieces/kept](../../tests/pieces/README.md) has a loop of this kind. A
constructor has no second run, and neither has a contract that is split into a
router and facets: one that keeps more words than the stack has over a buffer is
not laid out.

Array payloads must begin above the scratch used by the chosen code.
[variants.rs](../../src/codegen/structured/variants.rs) probes demand,
emits with the proposed base and checks the result. Increasing the
base can change a PUSH width, the schedule and scratch demand itself.
The retry moves the base forward.

See [memory](memory.md) for the proof obligations on each range.

## Forks and common tails

[branches.rs](../../src/codegen/structured/branches.rs) lays out a
region with its tail. A JUMPI has one fall-through successor.
A chosen side can fall directly into a join. The other may need an
explicit jump, possibly from a block placed after the common tail.

Several value choices with the same test can share one branch.
Both arms must supply their selected results in the join's order.
Grouping is useful when several values depend on the same expensive
expression on only one side.

A nested choice whose result goes directly to an outer join may reuse
that destination. The proof still identifies each selected value.
A branch on a raw calldata word can load the word at the test.
No source-level arithmetic is needed to make the word available.

[guards.rs](../../src/codegen/structured/guards.rs) includes reads from
requirements and their error payloads. A value used only in an error
argument is live until the failing branch can reconstruct it.

In an ordered frame an `if` ends its region, unless its sides meet again
([meets.rs](../../src/codegen/structured/meets.rs)). Each `Pass` renames the
words of its side to those of the join, and the first side that is laid out
sets the stack there. A side that falls into the join ends in a piece of code
of its own, a JUMPDEST where its last instruction is no POP or SWAP, since the
checker names the words between two pieces. No word is in memory at the join.

## Computed jumps

[regions.rs](../../src/codegen/structured/regions.rs) recognizes chains
of equality tests on the same node against small literals below 32.
A compact table selects a destination for the matching arm.

Review the selector, out-of-range handling and default arm together.
Two distinct full words can have the same low bits.
An index mask alone cannot establish the original equality test.
Check a selector just above the range and a value with matching low bits.

Every destination must land on an instruction boundary.
Relocation must preserve table references when code moves.
The [control-flow proof](control-flow.md) covers the possible targets.

## Loop layout

A loop's invariant fixes the order of the counter and state components.
The scheduler prices a turn including the moves back to this order.
The cheapest sequence before restoration can lose after restoration.

The initial jump can enter a test located below the body.
The taken edge then executes another turn. A count of zero exercises
the entry and exit while skipping the body entirely.

Loop shapes vary the counter depth and component order.
The decrement and next-state computations can move where dependencies
allow. A result can take its name in its current slot without an extra
round trip to the top.

A bounded search keeps the initial order, restores permutations by
cycles and allows spills near the DUP limit. It can miss a cheaper order,
and on large nested loops it can find one that the full search does not.
Inspect completed iterations before attributing a profile change to
the cost of a turn.

## The two searches of a stateless build

`Scope` in [optimize.rs](../../src/project/optimize.rs) says how the trials of
a search differ. A build runs the full search and then the bounded one on every
form of the source, and `Candidate::rank` picks among all of them: gas, then
bytes. The full search wins ties. A sum over the cases decides, so one case can
cost more than under the other search.

A trial ends at a limit on its work, which [effort.rs](../../src/effort.rs)
counts: stack layouts and sums of bounds. The limit is a multiple of what the
first development layout did, and at least a floor, which that one has itself.
Three trials in a row past it end the search they belong to. `most` and
`gives_up` in optimize.rs own the numbers. They count work so that neither the
machine, the number of jobs nor the cache changes the bytes. The cache keeps
that a trial ran past its limit, and no other failure.

Most sums are asked for again: by the passes over one kernel, by the variants of
one trial and by the trials of one build. [memo.rs](../../src/bounds/memo.rs)
keeps each answer with the sums that it took. A question is the list of bounds
known and the sum that is asked for, without the graph, so two graphs that have
a body in common share what is found of it. An answer that is given again counts
as if it were found again, and a trial ends at the same sum. The processes of a
build pass their answers on through files in its temporary directory. Which of
them is there first changes the time and nothing else.

With more than `BUNDLE_FRAMES` frames and an array, a project starts as a bundle
of relocatable frames. Its ordinary layout can exhaust the stack before it says
that the code is too large. `[build] split = "never"` turns that off. The frames
are those of one [set](reader.md#shared-definitions), and a bundle found this way
ends the search of that set alone.

## Hash and call placement

A whole-word hash reads consecutive words in memory.
A partial-word hash can use overlapping stores where later stores
repair every overwritten byte that matters. A single low byte may
use MSTORE8. The proof checks the final input byte by byte.

A helper whose outputs form consecutive parts of one hash can write
directly into the destination. Check whether the last store extends
into the following part. A later short suffix may need to be written
after the entire call sequence.

[frames.rs](../../src/codegen/structured/frames.rs) gathers callees,
including those inside loop bodies. [depth.rs](../../src/codegen/structured/depth.rs)
checks the final instruction sequences before appending data.
It includes callee peaks in caller stack summaries.

For a split, keep offsets relative to their emitting unit until linking.
The [planner](auto-partitioning.md) resolves relocations per runtime.
An aggregate object archive can cross 64 KiB while each deployed
contract remains within EIP-170.

## Selecting a winner

Fast builds use a limited search. A release build can profile helpers,
try alternative frame placements and compare several schedules.
`-j` controls work in parallel. It must preserve deterministic tie order.

With a workload, single-runtime competition uses weighted execution
gas and then code length. The test set still constrains correctness.
Without samples, the static model prices execution and code deposit.
Bundle competition also accounts for deployment across modules.

A passing candidate must keep its own graph, proof inputs and linked
dependencies. Copying only the cheapest hex file can leave a stale
plan or rewrite. Use `tarn build --proof-only` and `tarn audit` on the winner.

The checker does not prove each layout that the workload passes. The search
hands over all of them in order, single runtimes and bundles alike, and
[ranking.rs](../../src/project/optimize/ranking.rs) takes the first with a proof.
Layouts of the same bytes, graphs and witness are tried once. Only a refusal of
this layout leads to the next: that of a proof generator, or a limit of the
kernel. A generated proof that the kernel does not accept, a generator that
crashes and a wrong answer in revm end the build, since they say that the
compiler is wrong. A refusal that the generator does not expect (`internal`) is
a gap in the proofs: it is counted apart, as `unexpected proof refusals`, and
under `--strict-trials` it ends the build. An `expected` one and a limit of the
kernel lead to the next layout under `--strict-trials` as well. A build that
ends with another than the cheapest says `Not the cheapest layout` with both
prices and sizes, and `make check` fails on that line.

### A code in place of another

A stateful build has no such search. `TxExport.lean` runs the optimizer for one
code at a time and takes another in four places: the order of the source for
that of `tarn __ask`, the code without a region for the one with it, the code
without a body for copies laid out in different ways for one that has such a
body, with a region or not, and the build for gas for one that shares code.
`src/project/tx.rs` adds a fifth, the search for gas after one for size that has
no layout or does not fit. How the first try ended decides:

| It ended with | Exit code of the optimizer | The build |
| --- | --- | --- |
| no layout, and `<name>.under` asks for a higher buffer | 1 | runs again with the buffer there |
| no layout, or a region of a form that nothing can enter | 1 | takes the other code |
| a file that could not be read or written | 2 | fails |
| a panic, a crash, or a check of its own that failed | any other | fails, as an internal error |
| a signal from outside | 130, 137, 143 | fails, as not finished |
| the reader has no other order or no region | none was run | takes the other code |
| the checker does not follow the code | 0 | takes the other code, and fails under `--strict-trials` |

In `TxExport.lean` a refusal is a `userError` and nothing else is, so that no
`catch` takes a full disk or a missing file for one. An order that `tarn __ask`
does not give is never a refusal. Lean runs with `LEAN_ABORT_ON_PANIC=1`: a
`panic!` would else go on with a default value and its message would be lost.

## One objective for gas and bytes

An ordered frame is compared by `Objective` in `src/codegen/objective.rs`:

```text
TotalCost = byte_gas * bytes + runs * sum(w_i * gas_i)
```

`gas_i` is a way that returns, `w_i` the share of its method in the calls. The
price alone would let a call pay for bytes, so `allows` bounds each way as well:
`max_regress` over the layout that gas alone chose, and 16 gas for a way that
reverts. The two presets are values of one type:

| | `gas` | `size` |
| --- | --- | --- |
| a byte | `byte_gas` of the fork | worth more than any gas |
| a way that returns | `max_regress`, 0 by default | 35 gas |
| a way that reverts | 16 gas, or `max_regress` where that is more | no limit |
| bytes counted | as laid out | once code is shared |

The limits are for the layout. Code shared on a way that reverts is outside of
them, in both presets: it is free in the price as well, and such a way can pay
33 gas for each stretch of it. So is a mask that `size` computes in place of a
long PUSH, for 11 gas each time: every layout of that build has it, the first one
too. A frame that comes to these layouts because it was over its limit is
compared with the build for gas way by way (`fit_note`), and what the build says
of a method has all of it. A way that returns pays for shared code out of
what the layout left of its `max_regress`, and has no limit under `size` or in a
frame over its limit of bytes.

With a `max_regress` of 0 a way may not cost more than in the last layout kept
either, and turns are left out of the price, since none can get dearer. With
weights or a regress a loop is priced at four turns.

`outline` finds copies of code in a finished frame, and `Objective::gain` says
which of them to share: the bytes saved against the gas of the calls that pass.
A group gives up its copies from the coldest on, as many as gain the most, so a
hot copy stays in place while the others share a body. `passes.rs` reads the
heat of an instruction off the jumps: the weights of the arms of the dispatch
that lead to it, four times that in a loop, and 0 where the call can no longer
return. It overstates what a call pays, since a call need not take every side of
a method. Whatever form a body has, a pass that makes one asks the same two
functions.

For a frame over its limit `fit` looks for the least price of a byte at which
the code fits, by doubling and then by halves, and of the layouts met on the way
that fit takes the one whose calls pay least. The search is greedy: a longer
stretch goes before a shorter one, and one that takes too many SWAPs is dropped
without a try at a part of it. The checker follows the result through `sites`
as it does for `opt = "size"`, and needs no rule for it.

Copies of one helper find its arguments at other depths of the stack, so their
DUPs and SWAPs differ and no stretch repeats. For a frame over its limit
`unify.rs` groups stretches by what they compute: the instructions that are no
moves, each with the words that it takes, where the words found on the stack go
by the order of their first use. It lays one body out over a stack of the
arguments alone, and searches for the cheapest moves before and behind each
call. Such a body takes instructions that read nothing but the stack, with jumps
forward and tests that end the call, at most 5 words, and leaves 2 at most. A
call pays at most 60 gas over the dearest way through its copy, and a copy that
was laid out badly can make that nothing. `fit` looks for the price twice, with
such bodies and without, and takes the result whose calls pay less, without on a
tie. The first try, on the layouts for gas, is over the limit by the copies that
are alike alone. A frame within its limit and `opt = "size"` never come here.
Such a body has its words in an order of its own, so a stack near 1,024 words can
go past it. `fit` leaves that code out, and without another the frame counts as
over its limit. Shared copies that are alike and fail so are a bug, and so is any
other failure, with such a body too.

`<name>.unified` says that a code has such a body. If the checker does not follow
that code while the witness is made, TxExport.lean builds again with `--unify 0`,
the same way with only the copies that are alike, and only then without any shared
code. A region does the same by itself. A strict build ends there. A proof that the
kernel refuses later ends any build.

Measured with Morpho Blue for gas, 200 runs, under a limit of 12,900 B made up for
it, where the build with a region is kept. 7 of its 41 bodies are of this kind:

| | Bytes | Over the build for gas by the model, the 28 methods in all |
| --- | ---: | ---: |
| With them | 12,892 | 4,568 gas |
| `--unify 0` | 12,891 | 5,043 gas |

13 methods pay less, 14 the same and `liquidate` 10 gas more. The smallest code
is hardly smaller, 11,830 B for 11,847. Under 12,500 B `fit` goes to the layouts
for size and takes 12,444 B without such a body, whose methods pay 3,645 gas: it
does not look there as long as the layouts for gas fit. `Statements` of the first
row was proved in 654 s with 3.5 GB at the peak.

A [region](../../formal/Tarn/Tx/DESIGN.md#regions-in-a-project) comes with
another graph, so it is a build of its own (`lean_region`): the same options, the
same sharing over the result, and the same price. `<name>.price` has what the
first build came to, its bytes and the gas of each method. The ways of two
graphs cannot be paired, so a method counts by its dearest way that returns, and
no way has a limit of its own. A build that fits goes before one that does not
(`Price::beats`). So a region is tried only where a call may pay for shared code
without a limit: for `size`, and for a frame over its limit of bytes.

## Investigating a regression

1. Record the source, manifest, flags and calldata bytes.
2. Compare fast and release outputs on the same input.
3. Check whether the chosen graph, frames or contract count changed.
4. Separate opcode cost, copies, jumps and memory growth.
5. Locate the responsible branch, turn or call in `tarn test --profile`.
6. Check the other paths, especially reverts and zero-trip loops.
7. When output should be unchanged, compare actual bytes and hashes.

See [testing](testing.md) for model comparisons and tamper checks.
