# How the optimizer lays code out

The order of the copy that is lowered, what is kept in memory, branches,
a chain of tests as a jump by a table (with the checker's rule for it),
the shape of a loop's turn, and the depth of swap.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## The bar (2026-12-09)

The measure of this tool is not that a stage is better than the one
before but the figures below. Each stage's report begins with this
table and today's value of each row.

| | Today | The bar |
|---|---|---|
| `sphincs` written plainly (`.context/heldout/sphincs-plain`, the source as it is), with its theorem | 88,565, with its theorem (100,428 until the reader took a chain by cases of its steps, 102,959 and none until rows 0 and 2, all 2026-12-09). Built no further: what the transformations that have a design would reach is 68,550 to 69,550, an estimate | 58,850 or less: the code assembled by hand, as published |
| `hash2` | 19,217, held out and proved (36,000 until the layout of 2026-12-09): **passed** | 19,898 or less: the layout written by a fixed rule (`tools/lay.pl`) |
| one turn of the held-out verifier's Merkle layer | not built; 437 the project's own | 338 or less: the jump written by hand |
| `Poseidon2TornadoVerifier.verify`, the whole call | not built | 2,330,568 or less, the project's own; and by stretch: quotients 955,027, the evaluator's body 519,163, FRI 440,074, the trace's Merkle paths 278,780 |
| `TinyVmPoseidon2TornadoVerifier.verify` | not built | 3,224,526 or less |
| `TinyVmBlake2bTornadoVerifier.verify` | not built | 5,270,963 or less |

`WideFibVerifier` is not in the table: its gas is no goal. It is the
smallest verifier that goes through all of the common machinery, and
so the first to be built whole; its measure is that it is built and
proved.

The order: `hash2`'s layout; the plain `sphincs` to the hand code (a,
b and c of "Against code assembled by hand" in `layout.md`, and a loop
in a function that writes at an address); the rest of control flow in
a turn; arrays.

## The order of the shared copy

- The shared copy is put in an order of its own (`FGraph::ordered`), so
  that where the source first wrote a constant or a calldata word, and
  which operand of a sum or a product it wrote first, do not reach the
  optimizer: a body's parameters first, then the constants and words read
  from more than one place, by kind and value; one read from a single
  place just before its reader, so that the constant of one turn of a
  repetition stays inside the turn; a sum or a product names first the
  operand that comes first. Before this the permutation written as
  ordinary functions, whose diagonal constants are first read inside the
  first partial round, lost a turn of its loop (55 for 56) and differed
  from `permute` by tie-breaks. The nodes that compute keep the source's
  order: that order is the schedule the code runs in, and it stays the
  source's to give. Measured with the default search, ordering those too,
  from what is returned back through what each instruction wants deepest,
  took 11 gas off `mulDiv` (418 to 407) and 21 off the key check, and put
  573 on the permutation (13,224 to 13,797) and lost its loop. Trying both
  and keeping the cheaper is open, at twice the search.

## Constants and values kept in memory

- Where the wide constants read more than once do not all fit on the
  stack beside the values, a straight-line build keeps the less read of
  them in memory, after the words it returns: stored once at the start,
  loaded with a PUSH and an MLOAD at each read, six gas for the three of a
  DUP (`Builder::stored`, `store_beyond`). `emit` tries that only where
  the build with all of them on the stack fails, with 0, 2, … 12 kept
  there, and keeps the cheapest by gas and size, so no build that worked
  before changes. The checkers needed nothing: both already follow an
  MSTORE and an MLOAD at a literal offset. A kernel with no branch and no
  loop that is not field arithmetic alone (`emit_structured`) does the
  same with what it computes: where the build fails, the most read of
  the computed values go to memory where each is computed, as few as
  make a build (`Builder::spilled`; the quintic product, five). Memory
  is the optimizer's: a source never reads or writes it.

## Branches

- A branch is laid out with the side not taken falling through the JUMPI
  (`fork`, `side`, in `structured.rs`). Of its two sides the costlier
  (`weight`) is the last code before the join and falls into it; the
  other jumps there. Where the costlier is the side not taken, the side
  taken is laid out apart, after the rest of the code (`Apart`): its
  JUMPI goes there and it jumps back. A side that ends in a branch whose
  value is its own does not come back from it: that branch's sides go
  straight to the outer join, so a chain of branches costs a path one
  jump at most, and its costliest path none. The plan is nested as
  before, the inner join at the same place as the outer one; the
  generator reads its state as the outer `ite` with `choose_sound` once
  more, and no rule changed: `cforkVal` asks nothing of where a JUMPI
  goes, and `choose_sound` moves no code. Measured: a WOTS chain with 0
  to 3 steps left 61, 178, 267 and 331 gas, then 72, 177, 254 and 296;
  `mulDiv` 418 to 407 on its costlier path and 151 to 162 on the other;
  the sponge 26,638 to 26,627 with two permutations and 13,276 to
  13,287 with one. The cheaper side pays the 11 gas the costlier saves.
  Which way a call goes more often the tool does not know: `--fall-cheap
  1` lays a kernel out with the cheaper side falling into the join
  instead, and `mulDiv` is built so (151 and 418 again). A side that ends
  in a branch still shares the outer join with it.
  Not done: a JUMPI straight to the join where the side taken computes
  nothing (it would have to leave the values only the other side reads
  on the stack past the join), and the same for a side not taken, which
  needs the fact about `iszero x` read as one about `x`.
- A kernel that branches is laid out more ways than as written, and the
  cheapest kept by gas on the costlier path over `--runs` calls plus 200 a byte
  (`emit_unit`, `Variant`): with each operation that only computes run
  just before the first that reads it, a reader inside a side counting as
  its branch (`late_order`), so that what a later branch reads does not
  lie on the stack through an earlier one; with a part that hashes on
  more than one side take, the same word at the same place, stored once
  before the first branch (`parts_ahead`); and with both. One that is
  only smaller is not taken where it makes a way through dearer, and the
  build's report names the ways a kept one makes dearer. The order as
  written stays where the kernel has a requirement, a loop or a hash a
  bit places, which are laid out by an operation's place. The reader
  binds the arguments of every component of a tuple before the first
  component's body, so `chainBlock` of `examples/sphincs` computed four
  calldata words and four counts before its first branch: with the
  later order and the tree's word stored ahead the function's costlier
  path went from 1,307 gas to 1,235.

## One branch for the choices of one test

Written on 2026-12-07 before the code, as the design; what was built
and measured follows it.

- What it is. Each `ite` was a branch of its own: k values chosen by
  one test were k JUMPIs on it, and what two of them read on the same
  side lay in neither side and was computed on every path. Now the
  choices of one test in one region are a group (`together`, a way of
  laying a kernel out like `late`, `ahead` and `ways`): one JUMPI, a
  side that computes what any of them takes on that side, and a join
  where each of them is a value.
- Which choices. Those of the same test and the same region, joined to
  the first of them in the order (the leader), where the branch is
  laid: a later one joins if everything its sides read from outside
  them is computed before the leader. One that reads what is computed
  later, a call's result or a value chosen before, starts a group of
  its own. Nothing is moved: the order as written stays, as a kernel
  with a requirement needs.
- The sides. A side of a group is what the outputs reach only through
  that edge of its members, all of them at once (`reach`, with every
  such edge left out): what two choices read on one side is in the
  side. A call whose results lie on the same side of several choices
  of one test is then made on that side, and not before the branches.
- A requirement inside a side. The reader writes a requirement under
  a choice as `ite t c 1` (`reader.md`). Where the requirements next
  to be tested are members of the group, each with a side that is a
  number other than zero, they are tested inside the sides: the side
  that has `c` tests it there, with the requirement's revert, and the
  other tests nothing. A requirement that another one, no member,
  comes before is tested after the join as before, on the value the
  join gives it. A member that only its requirement reads has no
  value at the join.
- The checker's rules are the ones there are. `chooseOk` reads each
  slot of a join by itself, as the `ite` node whose side the slot
  holds, so a join of several values on one test was always accepted;
  `cforkVal` asks nothing of where a JUMPI stands. `Check.lean` and
  `Sound.lean` are not touched.
- What `Gen.lean` reads and writes, which is what changes:
  - The plan's `JOIN` line names every choice the join gives a value,
    and after a `;` the requirements tested inside the sides (`JOIN 12
    15 ; 9 14`). A plan of one choice reads as before. `Gen` gives each
    slot the two sides hold differently the `ite` of the line that
    `slotChoose` accepts for both, and refuses a join with a slot none
    fits.
  - A `REQUIRE` inside a side finds on the stack the side's word, `c`,
    and not the requirement's node. `Gen` reads the state at the JUMPI
    again with that slot as the node, by `choose_sound` and the fact
    of the branch the path took, once for each choice between `c` and
    the node, and then `forkVal_sound` on the node as before: a piece
    to the JUMPI (`segOk`), a `chooseOk`, and a `forkValOk` of no
    steps.
  - On the side that does not test it, the requirement is known: its
    node is the `ite` whose side here is a number that is not zero.
    `Gen` proves that where the side begins, from the branch's fact:
    `slotChoose_sound` with the literal's tag gives that the node's
    value is that number, one more `chooseOk`-like check
    (`slotChoose μ ctx t false (.is r) (.lit 1)`, by `decide +kernel`)
    and no new rule. The fact has a name like one a test gives, and
    `Held` and `FailsAt` take it as they take those.
  - The join's theorem takes, beside the facts of the path before the
    branch, one for each requirement its `JOIN` line names: each side
    gives the one it tested or was given, and what follows the join
    has them all. A side that has none for a requirement named is
    refused by `Gen` ("a side neither tests nor knows").
- The cost model. A requirement's revert inside a side is priced as
  `evmrun` reads it: the gas up to its JUMPI at the costlier way's
  price, which is the side's own gas and what the sides around it
  save (`Mark::Revert`, set when each branch around it is done).
- When it is taken. As the other ways are, by gas on the costlier
  path over `--runs` calls and 200 a byte. `no_way_dearer` compares
  paths by their tests (`Step`), since layouts can have different joins.
  Returning paths have zero allowance. Since [c-5](../archive/codegen-c5.md),
  a matching failure can cost up to 16 gas more per comparison if the
  maximum modeled return cost or code size strictly falls. This pays
  for checking two predicates before the first failure and landing on
  a shared empty revert. Payloads and failure order are preserved.
- Not done: `late` with it (the order just before a first reader
  would have to know the groups); a choice joining a group whose
  leader comes before something it reads, by moving that; a group
  among the tests of a jump by a table; a choice of the same test in
  a region inside the group's, and a member left in its group after
  a call's result moved out of its side ("After b, and c tried"
  below has both).

### Built and measured

Built on 2026-12-07 as designed: `together` in `structured.rs`, and in
`Gen.lean` the plan's `JOIN` line, a requirement read again inside a
side (`readAs`), the fact a side is given (`Reading.given`) and the
facts a join gains. `Check.lean` and `Sound.lean` are as they were.
Figures are the model's (`<name>.gas`), which `evmrun diff` and
`evmrun cost` hold every call to, unless a line says they are means of
runs.

Two artifacts changed, both of `tests/control`. Every other code, 56
of 58 from the 28 commands of the Makefiles' `regen` targets, came out
of the old binary (`5843c99`) and of the new one as the bytes kept
(`cmp` of each). No artifact has a loop that changed, so no turn did.

| | `pickPair` before | after | `sideAsk` before | after |
|---|---|---|---|---|
| Size | 146 B | 108 B | 95 B | 65 B |
| Branches (`FORK` lines of the plan) | 4 (2 in the kernel's code, 2 in a function) | 2 | 3 | 1 |
| Costlier path | 349 (no call takes it: 346) | 184 | 169 (163) | 88 |
| Each way that returns | 323, 332, 337, 346 | 136, 145, 184 | 154, 163 | 82, 88 |
| Each revert, with its data | 312 | 157, 173 | 78 (the divisor), 139 (the error) | 77, 81 (the same two) |
| Sides (`side <pc> <less if taken> <less if not>`) | 43: 7, 0; 69: 7, 0; 110: 0, 3; 123: 12, 0 | 16: 0, 48; 84: 0, 39 | 16: 5, 0; 40: 0, 6; 70: 10, 0 | 12: 6, 0 |

- No way through got dearer. In `pickPair` the dearest call after
  costs less than the cheapest before, returning or reverting; in
  `sideAsk` the two returns were 154 and 163 and are 82 and 88, the
  divisor's revert is 1 less and the error's 58 less. `pickPair`
  made both its calls before its two branches; now each is made on
  the side that reads it, and its one requirement, a choice of two
  conditions, is tested on each side on that side's condition (two
  reverts where there was one). `sideAsk`'s three branches on one
  test are one, each side testing its own requirement.
- The model's costlier path is now one a call takes, so `path:any` is
  gone from the two lines of `make cost`: `evmrun cost` finds 246 of
  999 returning calls on it for `pickPair` and 625 of 802 for
  `sideAsk`, and no way no call took.
- Beside Solidity's (`evmrun diff`, 5,000 calls of each kind, all
  agreeing, each call of ours at its model's price; means of the
  runs):

  | | Inputs | Solidity | Before | After |
  |---|---|---|---|---|
  | `pickPair` (Solidity 157 B) | any words | 305 | 330 | 159 |
  | | first word below 4 | 288 | 334 | 149 |
  | | first below 4, the others below 3 (1,240 revert) | 268 | 326 | 144 |
  | `sideAsk` (Solidity 119 B) | any words (2,471 revert) | 225 | 145 | 82 |
  | | both below 4 (966 revert) | 225 | 143 | 83 |

- The proof files (`/usr/bin/time -l lake env lean`, before and
  after): `PickPairArtifact.lean` 584 lines, 1.81 s and 1.54 GB to 537
  lines, 1.64 s and 1.50 GB; `SideAskArtifact.lean` 257 lines, 1.30 s
  and 1.45 GB to 207 lines, 1.21 s and 1.43 GB.
- Tamper cases only one branch for several choices gives rise to,
  written by `tamper-calls` and both refused:
  - `asked` (`pickPair`, `sideAsk`): a side whose requirement tests
    another word, by one DUP or SWAP of the piece before its JUMPI
    changed. The piece is still checked (`segOk`), the JUMPI is no
    test of the requirement's node as the stack stands (`cforkVal`
    gives nothing), and the state cannot be read as one with the
    node on top: `chooseOk` is false.
  - `slots` (`pickPair`): a join of one branch for two choices that
    says each lies in the other's slot. The right reading passes
    `chooseOk` from both sides and the crossed one fails from both.
  To find the calls of a kernel whose calls now lie inside sides,
  `reach` in `Gen.lean` goes into a branch's sides.
- A requirement known before a branch, or asked by two members of
  one, is one fact at the join (`Gen` gave the join's theorem a
  second, unused hypothesis for it: seen as four warnings on `pow`).
- Seen in `sideAsk`'s code and not done: a side that ends at its
  requirement's JUMPI jumps to a JUMPDEST just before the join's own
  (1 gas, 1 byte), and the other side reaches the join by a JUMP
  where it could fall through with the sides exchanged.

Held-out functions, built again with their sources as they were
(`testing.md`):

| | Before | After |
|---|---|---|
| A, the Merkle path over Poseidon | 11,041 B, model 16,792 | the same bytes |
| C, MiMC | 11,082 B, model 16,964 | the same bytes |
| F, `pow` | 2,469 B, model 3,308 | 2,052 B, model 2,571 |
| B, the verifier's relations | refused in both forms | refused at the same operations (it has no choice) |

`pow` chooses among three logarithms and an early answer for a zero
base or exponent, each a function called: the calls were made before
the branches, on every path. One call each (`evmrun call`), the
baseline behind its entry (146 gas of it the entry), the code here
called directly:

| Path | Baseline | Before | After |
|---|---|---|---|
| x = 1.05, y = 2 (the series near 1) | 2,022 | 2,231 | 1,701 |
| x = 0.95, y = 2 | 2,237 | 2,241 | 1,743 |
| x = 2, y = 3 | 2,456 | 3,182 | 2,293 |
| x = 1e30, y = 0.5 | 2,817 | 3,190 | 2,405 |
| x = 2^250, y = 0.9 | 2,772 | 3,146 | 2,382 |
| x = 0.5, y = 3 | 2,760 | 3,195 | 2,338 |
| x = 1e-9, y = 1.5 | 3,078 | 3,197 | 2,439 |
| x = 1 wei, y = 0.9 | 3,059 | 3,199 | 2,423 |
| y = 0 | 209 | 1,741 | 79 |
| x = 0 | 227 | 1,818 | 97 |
| x not below 2^255 (reverts) | 320 | 1,600 | 154 |
| y not below its bound (reverts) | 369 | 1,665 | 177 |
| the product above its bound (reverts) | 1,544 | 1,744 | 1,277 |
| the product below its bound (reverts) | 1,607 | 1,747 | 1,280 |

- Asked from a Solidity contract a call of ours that returns is 3,010
  more and one that reverts 2,858 (the call, cold, and the contract's
  own), as before the change.
- Means over the inputs of each kind (`evmrun diff`, 40,506 calls,
  all agreeing, each at its model's price), baseline, before, after:
  the series near 1 2,220, 2,233, 1,756; above 2,738, 3,170, 2,378;
  below 2,963, 3,196, 2,404; a zero 218, 1,538, 88; the three
  reverts 320, 1,600, 154 and 369, 1,656, 177 and 1,688, 1,738,
  1,303; the edges 1,716, 2,239, 1,420; random words 357, 1,637,
  171.
- It was dearer than the library on every path and is now cheaper on
  every one, as each is called. With the library's entry taken off
  (146) the two early answers are 16 dearer here, 79 and 97 for 63
  and 81: this code reads its two words and returns one whatever it
  computes. On the others it is 17 (x = 2, y = 3) to 493 cheaper less
  the entry. The proof file is 12.9 s and 1.79 GB (15.3 s
  and 1.81 GB before), and `pow_bytecode` rests on `propext` and
  `Quot.sound`.

What the optimizer takes, each command of every `regen` run with the
old binary and then the new one, on a machine doing nothing else
(seconds, old and new; `regen-both.zsh` of the scratch directory):

| | Old | New |
|---|---|---|
| `examples/algebra`, 8 kernels | 12.0 | 12.1 |
| `examples/babyjubjub`, 4 | 25.5 | 25.7 |
| `examples/calldata`, 2 and the 4 with loops | 329.5 | 328.0 |
| `examples/math`, 8 | 31.0 | 31.1 |
| `examples/merkle`, 2 and the 3 with loops | 309.6 | 310.3 |
| `examples/poseidon` | 260.7 | 252.3 |
| `examples/poseidon2` | 83.2 | 84.0 |
| `examples/sphincs` | 47.2 | 48.0 |
| `examples/starknet`, 2 | 56.3 | 55.7 |
| `tests/control`, 15 | 23.9 | 24.1 |
| `tests/hash`, 3 | 119.6 | 122.3 |
| `tests/straight`, 3 | 14.3 | 14.3 |
| All | 1,312.8 | 1,307.9 |
| A (held out) | 153.5 | 155.8 |
| C | 41.4 | 41.1 |
| F, `pow` | 5.8 | 8.9 |

- A unit with no two choices of one test and no requirement a side
  asks is refused for this layout before any search, so it costs
  nothing: every line but the last is within 3.3% either way. `pow`
  has such choices in its own code and in two functions, and each is
  laid out twice more (the parts of a hash stored ahead or not): 3.1
  s of 8.9.
- A first run of this table, made while Lean processes left by a
  probe were still running, gave 347 and 480 s for the loops of
  `examples/calldata`: not the binaries, as this run shows.
- B was built again in both forms and is refused at the same
  operations after 95 s (called) and 186 s (written out).
- `make check` after it: 363 s and 2.97 GB at its peak (`/usr/bin/time
  -l`), with the Lean files that import `Gen.lean` built again.

## A chain of tests as a jump by a table

- A chain of tests of one node against numbers below 32, `choose (weq n
  0) x0 (choose (weq n 1) x1 ...)`, may be one JUMP to a place read from
  a table (`Switch`, `Emitter::switch`, in `structured.rs`): `PUSH32
  table, SWAP1, BYTE, PUSH2 place, ADD or SUB, JUMP`, 24 gas with the
  JUMPDEST on every way, where a chain's tests cost 22, 43, 64 and 63.
  The table is a literal of 32 bytes in the code: the byte at a number
  tested is how far its side lies from the side of no test. BYTE leaves 0
  at an index of 32 or more, so the node may be any word and nothing
  tests it: 0 is the side of no test, which therefore lies first of the
  sides (ADD) or last (SUB), last where it is the costlier and falls into
  the join. What a side not taken computes beside the next test, each
  side past that test computes for itself, since no place lies between
  two tests. The lower check has one rule (`cway`, in `Check.lean`;
  `cway_next`): a word tagged `Tag.way sel vals` is `vals` at node
  `sel`'s value, and the last of them where the node is that many or
  more. BYTE of a literal at an index that is exactly a node the witness
  names gives the literal's 32 bytes and a 0; ADD or SUB of a literal on
  top keeps the tag, each of the values changed. A JUMP on such a word
  leads to a state at each place, all JUMPDESTs (`cways`, `waysOk`), and
  `ways_sound` (with `ways_to`, `ways_in`, `ways_at`) says that what
  holds from each, where the node is that state's number or at the last
  that or more (`way_is`, `way_past`), holds from the jump. The table
  and the place are numbers of the code alone: the kernel of words has no
  node for them. The plan names the node and the chain's outermost `ite`
  (`WAYS`, a `CASE` for each side, `JOIN`); the generator reads each test
  as a fact from the node's value (`eqNum`, with `eqNum_hit`,
  `eqNum_miss`, `eqNum_past`) and each side's end as the chain's value
  with `choose_sound`, a test at a time from its own outwards. No rule
  of the upper check changed. It is one more way a kernel that branches
  is laid out (`Variant::ways`), tried with each of the others. Measured
  on two pieces of the leanSPHINCS verifier that were kernels of their
  own, a chain and a one-time leaf, no longer kept since the whole
  verifier of `examples/sphincs` holds both (the figures here are of
  when they were): `chain` with 0 to 3 steps left 72, 177, 254 and
  296 gas, then 72, 152, 215 and 258, for 168 B in place of 152; the
  one-time leaf with three steps a chain, one and none 20,779, 12,923
  and 6,715, then 18,251, 11,467 and 6,619, and 12,967 on average where
  the verifier's statements take 13,323, for 1,071 B in place of 965.
  `tamper-calls` has what only these rules refuse: the table's bytes for
  two values exchanged (`table`), every place one past its JUMPDEST
  (`places`), and the index said to be another node (`node`).
  A side that lays out nothing, the stack at the jump being the layout
  the sides meet in, has no code: its byte leads to the join, which
  lies past every side, so the bytes are then added to a place before
  the sides. Where the node may be any word, byte 0 must stay the side
  of no test, which then has to lie first and have code. Where the node
  is an AND with a number below 32 the checker asks a place for each
  value up to that number alone (`waysOf`, in `Check.lean`, with
  `waysOf_sound`; the rest of `cway`, `cways` and the `ways_` rules is
  as it was): every value has its byte, counted from the JUMP's own
  place, and a value past the number would find 0 and jump to the JUMP,
  no JUMPDEST. A chain that tests such a node against the number itself
  or more is left a chain of tests (`find_switches`). Measured: the
  leaf with no step left 6,619 to 6,043 (16 calls, three chains each,
  12 gas), 12,823 on average, 1,056 B; the other two ways and every
  other artifact are the same bytes. `tamper-calls` has `mask`: the
  mask 3 said to be 7, in the code and in the kernel of words, which
  asks a place of four values that have none. Not reached: the leaf's
  fourth chain, whose count is a shift with no mask and whose side of
  no step pops the chain's address word (`SWAP4 SWAP2 POP`, 8 gas, and
  the 12 of its jump), and `chain`, whose count is any word and whose
  side of no test is the costliest and falls into the join.
  `skipWayPlain` of `tests/control` has a side with no code where
  the node is any word.
  The table is pushed before the operations that compute the node for
  the jump alone, where that is cheaper: the node then comes to lie
  over it and the `SWAP1` is not needed. `Emitter::switch` schedules
  the jump three ways and keeps the cheapest, the first on a tie: as
  above; with the table pushed before those operations; and with them
  run last, where nothing after them reads what they make. So that a
  word loaded at the start can be one of them, a kernel with such a
  jump schedules what every path needs first together with its first
  operations (`Emitter::lead`). The checker and the witness are as they
  were: BYTE still finds the index on top of a literal. Measured:
  `chain` 72, 152, 215 and 258 gas to 69, 149, 212 and 255, 167 B; the
  leaf 18,251, 11,467 and 6,043 to 18,075, 11,291 and 5,883, 12,651 on
  average. Not where the node is a function's argument, which lies
  under the return address (`twoWaysPlain`, the same bytes).
  `twoWaysPlain` of `tests/control` has the jump in a function, with
  the side of no test first (`ways_in`); `skipWayPlain` has it in a
  kernel's own code (`ways_sound`); `landWays` there has it in a
  function that writes at an address (`ways_at`), on a masked node,
  with a side that has no code, and so does the verifier of
  `examples/sphincs`. No kernel reaches `ways_to` or `forkVal_to`: a
  turn of a loop is followed with them, and a branch in a loop's body is
  not laid out. Not done:
  a table of as many bytes as the node has values, read at the node plus
  a number, where the node is an AND with a number (25 bytes less for 6
  gas); a bound on a node that is no AND (a shift of a byte, as the
  leaf's fourth count is); the dispatcher of a contract.

## Loops

- A turn of a loop is scheduled to the layout its head expects:
 of the
  schedules the search ends with, the one cheapest after the swaps that
  bring it there (`run_to`), the cheapest before them kept on a tie.
  Taking the cheapest before and then settling cost Horner's rule 6 gas a
  turn.
- A loop tests its counter below its body and is entered by a jump to the
  test: one jump a turn where a test at the top took two (11 gas a turn),
  and nothing more for a call with no turn. The checker's head is the
  test, and no rule changed: `loop_sound` asks only that the head forks
  on the counter and the taken side comes back to it.
- How a turn is laid out is searched (`Shape`, in `structured.rs`): which
  stack slot each component of the state and the counter take at the test
  (every order of up to three components and the counter; for more, the
  counter at each depth over the state in either direction), and where in
  the turn run the operations that only make what the next turn starts
  from, which are the decrement and any next value that one instruction
  makes and nothing else in the turn reads (`LoopIds::moved`). These are
  tried together where that is at most 2,000 layouts. A layout is taken
  only if neither a turn nor the call with one turn costs more than with
  the state in its order under the counter and each operation where it
  was written. This is the one place the optimizer moves a computing
  step of the source: the order of the others is still the source's.
  A next value takes its name where it lies on the stack (`named`), with
  no instruction; bringing each to the top to name it cost two swaps a
  turn. A hash is two operations, its stores and its KECCAK256, so that
  a turn may count down between them. The plan's `HEAD` line names the
  slots for `Gen` (`headState`). Measured, a turn: the array sum 68 gas
  to 48, Horner's rule 100 to 73, `roundsPlain` 129 to 110.

## Depth of swap

- Every build is made at two depths of swap, six slots and all sixteen
  (`codegen::deeper`). The deeper one is kept only where it is cheaper by
  gas over `--runs` calls plus 200 a byte than the build kept without it,
  and no way through the code costs more in the model: the costlier path,
  a turn of a loop, the way to each revert, each side of each branch
  (`Structured::paths`). Where two copies of a kernel, shared and as
  written, cost the same, the one whose other ways cost less is kept:
  taking the first made a revert of the key check 9 gas dearer, from the
  commit that began to share until this rule. Neither is better everywhere: deeper swaps find
  layouts the other misses and crowd others out of the beam (measured:
  the quintic product 856 gas to 726, the product in GF(2^128) 1,364 to
  1,291, the key check 750 to 747, and with its requirements 768 to 765
  at 9 gas more on a revert, which is not taken; the quartic product would go from 472
  to 480, and keeps the first). The second search has a limit on its
  work, eight times what the first did, and is not tried where the first
  did more than `WIDE_UP_TO`; work is the stack layouts looked at
  (`WORK`), not time, so that a build is the same on any machine. Past
  the limit the first build stands: the permutations, the Poseidon
  hashes, `gf128MulBits` and Horner's rule, whose search is long with its
  layouts. `--swap N` asks for one depth alone. With this no artifact
  keeps a computed value in memory any more: the quintic product and
  `gf128Mul` fit the stack with the deeper swaps. `Builder::spilled`
  stays for a build that fails at both depths, and `--spill` to measure
  it: on `gf128Mul` each value there adds about 22 gas.

## Copies nothing reads, where no arrangement is within reach

- The search for one operation's operands (`arrangements`) takes the
  cheapest moves: a value read for the last time from deep in the stack
  is copied, 3 gas, and what it was copied from stays where it lay. A POP
  is offered for the top alone, and `debt` counts such a copy at 5 (2 on
  top), what a SWAP and a POP cost, so that dropping it never ranks
  ahead; how far it pushes what lies under it is counted only for the
  next operation's operands. Under enough of them a value still to be
  read lies past a DUP16 and the build fails, "no stack arrangement
  within reach". Where no arrangement is found the copies nothing reads
  are now dropped first, the shallowest first (`cleared`, which `settle`
  already did for a layout a branch or a loop needs), and the search is
  made again from there (`run_with`). Only then: a build that found an
  arrangement keeps it, so no artifact changed (2026-12-07: every
  directory's `regen` with the new binary, 281 files, the same bytes).
  The case was the leanSPHINCS verifier with its checks and what it
  computes in one code: at operation 207 of the shared copy the stack
  held 23 words, 11 of them read by nothing, and the seed word to read at
  depth 22. That build was refused and the kernel as written was kept,
  4,168 B and 102,785 gas in the model for 3,888 B and 100,480 with
  `accepts` a function that is called, which is why it was one. Two
  other builds take the new way, the six-slot builds of `gf128` and of
  the quintic product (at operations 70 and 52); both lose to the build
  with swaps to any depth as before. Not done: never making such a copy
  where the read is the last (`tidy`, used only where a loop starts),
  which changes the rank of every schedule.

## Each operation where it is first needed, where no copy is laid out

The Honk verifier's relations (B of `testing.md`) are arithmetic with no
choice, and no copy of either kernel the reader writes was laid out.
Diagnosed on 2026-12-08, before anything was built: the stack at each
place a build stops (`ADDER_DBG` in a scratch copy of the optimizer,
which prints the stack with the reads each value has left).

- Why keeping values in memory (`Builder::spilled`, `--spill`) did not
  save it. With the relations called it is never tried: `emit_shaped`
  tries it for a kernel with no loop, no choice and that is no
  function's body, and a call is a loop with no count, so neither the
  kernel that calls nor a body is one. With the relations written out it
  is tried, and takes none of what fills the stack: its candidates are
  the values computed and read twice or more, the most read first, up
  to sixteen. A calldata word and a value read once are not among them.
- What lies on the stack where each stops:

  | Form, copy | Stops at | On the stack | The operand out of reach |
  |---|---|---|---|
  | called, as written (the kernel's own code) | operation 20, the first of the batch | 32: the 31 results of the ten calls, each read once, and the modulus | the first result read, of the second call, 27 deep |
  | called, shared (function 5, the relation of six results) | operation 34 of the body | 21: the argument, the return address, the modulus, a constant, 5 calldata words (4 read once more), 12 computed (6 read once more, 4 several times, 2 copies nothing reads) | the argument, read once, under the return address: 19 deep with the two copies dropped |
  | written out, shared | operation 23, the first that is not a load or a reduction | 29: 12 calldata words with 4 to 23 reads left, the 11 reductions of calldata words, each read once, 4 constants, the modulus twice | a constant, 27 deep |
  | written out, as written | operation 793, the first of the batch | 40: 31 computed values each read once (the 31 the batch sums), the modulus three times, a calldata word, 5 copies nothing reads | the first value the batch reads, 36 deep |

- Which taken down would reach. Called: ten of the 31 results, but a
  result arrives on the stack from the call, so each costs a store and
  a load, 12 gas, where waiting costs nothing; or two of the 19 in the
  body. Written out and shared: the eleven reductions, were they made
  where they are read; the sixteen tries all stop at operation 23, for
  by then nothing a candidate is has been computed. Written out as
  written: fourteen or more of the 31, none a candidate; with one to sixteen
  values kept the build stops at operation 708 or at 795 to 809, a
  store further each time.
- So the wall is not the number of values a path needs at once but the
  order: in three of the four a value read once is made long before
  its reader. The source says so: the library fills an array of 31 and
  then batches it, and a relation computes its parts before it sums
  them. The order there was (`Variant::late`, `late_order`) was not the
  remedy as it stood: it is tried only for a kernel that branches, and
  it moves an operation to before the branch or the call that reads
  it, which in a kernel with neither moves nothing (tried: the same
  two operations, 23 and 793).

What was built, in `structured.rs` and `main.rs` alone:

- `needed_order`: from the words returned back, each operation is run
  where the first that reads it needs it, and of the operands of one
  operation the one at the end of the longest chain first. The results
  of a call are made together where the first is needed, so a call is
  made where the batch comes to it. Not for a kernel with a
  requirement, a loop, a choice or a hash, which are laid out by the
  place of an operation.
- It is tried only where no copy of the kernel was laid out
  (`Options::by_need`, set by `Kernel::structured`, and by `--placed`
  where neither form was): then every copy is laid out again, and a
  stretch with no branch that fails in the order as written is tried in
  this one. A kernel that was laid out is laid out as it was: a build
  that failed at six slots and was made with swaps to any depth, or a
  shared copy that failed beside one as written, does not come to be
  and win. And only where some stretch failed that has such an order
  (`order_untried`): a kernel refused for another reason is refused
  once, in the time it took before.
- `Check.lean`, `Sound.lean` and `Gen.lean` are not touched: the
  checker follows the code in whatever order it computes.
- The artifacts: every `regen` command's builds, with the binary of
  `26acfc5` and with this one, one after the other. With this one all
  62 codes kept are the bytes kept, and all 317 files beside them.
  With the older one 58 are: `pickApart` and `blendTwice` are what
  two changes since made them, and `lateSum` is refused. All the
  builds took 921.7 s with the older and 1,006.4 s with this one: 74
  of the 85 s are `lateSum`'s two, which the older refuses in 58 s
  and this one lays out in 132. The rest is the machine: T3 was 168.7
  and 177.9 in that run, and alone, with four binaries in turn and
  the first again, 170.8, 171.5, 170.7, 169.3 and 169.2.
- B, the source as it was, each form built alone (`adder lean`, the
  binary before and after, one after the other; the proof file with
  `/usr/bin/time -l lake env lean`):

  | Form | Before | After | Proof file | Calls that agree |
  |---|---|---|---|---|
  | written out | refused, 124 s | 3,619 B, 7,711 gas, 231 s; the copy as written | 13.3 s, 2.00 GB | 9,001 |
  | called | refused, 62 s | 4,114 B, 8,264 gas, 138 s; the copy as written | 14.6 s, 1.88 GB | 9,001 |

  Each agrees with the library called directly on the 9,001 calls of
  residues (38,120 gas there; 32,535 less its entry, which decodes the
  77 words into memory), every call at its model's price, and from a
  contract that asks it, 16,869 and 17,422 for the 47,278 of one that
  asks the library. The theorem of each is of the function as written
  and depends on `propext` and `Quot.sound`. On a word at or above the
  modulus the function read here is not the library's, as before
  (`testing.md`): the first of the 1,000 calls of any words differs.
  The ten relations as kernels of their own came to 7,144 written out
  and 7,603 called: the batch, 30 products and sums and what reaching
  31 values costs, is 567 and 661 more.
- What still does not build of B: the shared copy of either form.
  Called, function 5 stops in the new order too, at operation 33 for
  34 (its stack there was not printed). Written out, the
  shared copy stops at operation 83 in the new order with 21 on the
  stack: 13 calldata words, 12 of them kept for later reads, 4
  constants, 3 values read once, and the modulus the operation needs
  at the bottom. That is way c, a calldata word read again, which is
  not in. So the code kept reads a calldata word where each reader
  stands, 6 gas for the 3 of a copy, and shares nothing between
  relations.
- The others at the same wall, each built with the binary before and
  after: `computeSwapStep` with its requirements hoisted is refused at
  operations 3 and 4 as before, in 44 s for 44; `getNextSqrtPriceFromInput`
  is refused at 92 and 126 as before, in 25 s for 25; the leanSPHINCS
  `verify` with `accepts` written out is laid out as before, the same
  bytes (3,833 B, 99,437 in the model). The first two branch, and a
  kernel that branches is not tried in this order; the third has loops.
- The tests are `lateSum` of `tests/control`: `late-sum`, by `--placed`,
  where neither form is laid out, both are built again and the one
  written out is kept; and `late-sum-called`, the form that calls,
  alone. The binary before refuses both forms.
- The test made smaller, 2026-12-08. It was ten calls of a function of
  five operations, 245 B and 628 gas written out, 227 B and 1,005
  called, Solidity's 111 B and 1,453; its two builds took 131.9 s of
  the 150.0 s of `tests/control`'s builds (`regen`, each command
  timed), all but a second of it in the search with swaps to any depth:
  sixteen of them, of two copies of four kernels each laid out twice,
  4 to 15 s each to find no layout where a first build finds none in
  0.1 s. It is now
  nine calls of a function of two operations and their eighteen
  results, built with `--swap 6`: 149 B and 368 gas written out, 200 B
  and 707 called, Solidity's 105 B and 1,128, and the two builds take
  1.6 s. The flag is needed and says so in the Makefile: with nine
  calls the search with swaps to any depth lays the shared copy out
  (167 B and 422 written out, 207 B and 731 called, dearer than the
  order by need, which is then not tried), and a search that fails
  takes as long with the smaller function (with nine calls, the one of
  the copy as written: 8.2 to 9.6 s). A depth that is asked
  for is the only one tried, so the path is the one a kernel past any
  depth takes, without those searches.
- Not done, and seen here: a search with swaps to any depth that finds
  nothing takes seconds to say what a count would (a value below the
  seventeenth place with nothing above it to drop is out of reach of
  every move). An early answer there would change the work a build is
  counted as having done, which sets the limits of the builds that
  follow, so it needs every artifact built again and compared. How
  much of B's 138 s and 231 s is such searches was not measured.
- Not done: the order by need as one more layout of a kernel that
  builds as written, kept where it is cheaper. It would change
  artifacts, and whether any gains was not measured: the one case seen
  is the test above, 368 for the 422 of swaps to any depth. A kernel that
  branches, requires or loops is not given this order.

## A level of a tree beside the verifier's own code

Measured on the leanSPHINCS verifier's first known answer on 2026-12-06
and 2026-12-07, with `evmrun stretches` at every one of the 466 hashes
and, for the split of a stretch, a copy of the runner outside the
repository that prints `split`'s classes for a stretch. "Before" is the
artifact of `2014f4d` (3,888 B), "after" the one with a FORS level's
sibling read first (3,881 B, below).

| Stretch | Verifier | Before | After |
|---|---|---|---|
| entry and digest (2 hashes) | 522 | 503 | 503 |
| FORS tree 0's leaf, with the trees' entry | 558 | 699 | 699 |
| FORS leaves of trees 1 to 23 | 7,062 | 6,931 | 6,931 |
| FORS levels of tree 0 (9) | 1,224 | 1,364 | 1,343 |
| FORS level 1 of trees 1 to 23 (23) | 3,151 | 3,473 | 3,404 |
| FORS levels 2 to 9 of trees 1 to 23 (184) | 25,001 | 27,899 | 27,485 |
| bottom encoding | 386 | 323 | 323 |
| middle and top encodings | 343 | 392 | 392 |
| chain steps (192) | 31,154 | 30,446 | 30,446 |
| a layer's leaf hash (3) | 819 | 948 | 948 |
| a layer's first level (3) | 492 | 852 | 852 |
| a layer's levels 2 to 8 (21) | 3,402 | 3,732 | 3,732 |
| the top layer's levels 9 and 10 | 316 | 403 | 403 |
| after the last hash | 28 | 71 | 71 |
| all | 74,458 | 78,036 | 77,532 |

So the 3,578 was not "135 a FORS tree and 14 a level": it was 15.6 gas
at each of the 216 FORS levels (3,360), 15.7 at each of a layer's levels
2 to 8 (330), 360 at the three first levels, 87 at the top's last two,
129 at the leaf hashes, and 708 the other way at the chain steps.

By class, the whole call (verifier, ours before, difference): computing
38,553, 40,615, +2,062; copies needed 23,298, 25,511, +2,213; SWAP, POP
and copies not needed 3,644, 6,895, +3,251; branches and loops 7,739,
3,191, -4,548; calls 1,224, 1,824, +600 (76 calls of 24 gas: `forsTree`
24, `chainBlock` 48, `layer8` 3, `accepts` 1; the verifier's FORS loop
pays 615 in jumps where it calls nothing).

One level, as computing, copies needed, SWAP and POP:

| | Computing | Copies | SWAP, POP | All |
|---|---|---|---|---|
| FORS level, verifier | 81 | 50 | 6 | 137 |
| FORS level, before | 84 | 53 | 15 | 152 |
| FORS level, after | 84 | 53 | 12 | 149 |
| a layer's level, verifier | 96 | 62 | 6 | 164 |
| a layer's level, ours | 93 | 62 | 23 | 178 |
| the same level as a piece (`climb8`) | 93 | 62 | 18 | 173 |

No branch and no jump on either side. A layer's level computes 3 gas
less than the verifier's (it keeps the index shifted from level to level
where the verifier shifts the leaf's index anew), and the whole of its
+14 is SWAPs: the five operands of the hash (the address word, the node,
its place, the other place and the calldata offset) are all computed
before one operation that stores them, where the verifier stores each as
it is made and has nothing waiting. A FORS level's +15 was 3 of
computing (the bit taken and then shifted, where the verifier masks the
index shifted into place: `and(shl(k, leaf), 0x10)`), 3 of a push and 9
of three more SWAPs. In the whole a layer's level is 178 for the
piece's 173: one DUP of the address word and a `SWAP5 POP` of what it
was copied from, since under `layer8`'s own values the layout that only
swaps is past the search's six slots and five moves.

The order of a source's `let`s reaches the code: the operations that
compute keep the source's order (above, the order of the shared copy).
Measured, the verifier built with the three `let`s of `forsLevel` and
the four of `level` in each order (B the bit, S the sibling, J the index
halved, F the address's fields), a FORS level, a layer's level, and the
mean over the six known answers:

| `level` / `forsLevel` | FORS level | Layer's level | Mean | Size |
|---|---|---|---|---|
| B J S F / B S F (as it was) | 152 | 178 | 77,943 | 3,888 B |
| B S J F / B F S | 155 | 178 | 78,663 | 3,898 B |
| B J F S / S B F (kept) | 149 | 178 | 77,439 | 3,881 B |
| S B J F / S F B | 152 | 178 | 77,943 | 3,888 B |
| S J F B / F B S | 152 | 181 | 78,126 | 3,899 B |
| J F B S / F S B | 155 | 181 | 78,774 | 3,908 B |
| J F S B / B S F | 152 | 181 | 78,006 | 3,897 B |

`forsLevel` read the sibling first from here until 2026-12-07, with a
comment that said so, and reads the bit first again since (below:
where the verifier's gas stands). The mean falls by 504 and not by 3
at each of 216 levels: levels 1 to 8 of a tree are 3 less (192 levels,
576) and the ninth, the last before the tree's two results, is 3 more
(24 levels, 72). `level` is as it was:
no order makes it cheaper. Also measured and not taken, to leave the
source reading as the scheme does: a layer's eight levels written from
the leaf's own index, each with its shift (2 gas a level less, 63 in
all, 3,872 B with the sibling second).

The ways to make a level cheaper, with what each gains:

| Way | Gain | Measured or estimated | Lines | A rule | The source |
|---|---|---|---|---|---|
| `forsLevel`'s sibling first | 3 a FORS level, 504 in all | measured; done, and undone on 2026-12-07: a source is not rewritten for gas | 3 moved | none | rewritten |
| a layer's levels from the leaf's index | 2 a level, 63 in all | measured, not taken | about 12 | none | rewritten |
| a shift and a mask read as one | 3 a layer's level (174 to 171 as a piece, measured then); 78 in all | the whole is estimated | about 4 in the source; by the optimizer about 80 of Rust and 200 of Lean | `Refine.lean`, if the optimizer does it | either |
| a word that is 0 or a power of two as the bit that chooses a place | 6 a FORS level and 5 at a tree's first, 1,272 in all; nothing for a layer's level as written | counted from the instructions (below), not built | `Check.lean` about 40, `Sound.lean` 150 to 250, `Gen` 30, Rust 60, a mutant | `Check.lean`: a case of `placesOf` and `evalAt` | as it is |
| a hash's stores made as each value is made | 4 a FORS level, 5 a layer's level, 1,000 in all | measured, done (below) | about 60 of Rust | none | as it is |
| a last read moved and not copied | 1 a layer's level, 30 in all within the limit on the second build's work | measured, done (below) | about 60 of Rust | none | as it is |
| a call | nothing to gain: 24 gas each, 1,824 for the verifier's 1,839 of calls and loop jumps | measured | | | |
| the leaf hash's +43 | the end of the last `chainBlock` before it: two POPs (10) and four results written at an address plus a number, where the verifier writes at literal offsets (about 33); with the row above | the split is measured | | | |

Where that leads: a FORS level 152, 149 (done), 143 with the stores as
values are made, 137 with the bit's rule, the verifier's own figure,
whose 81 of computing is the hash, two stores, the copy and the
address's arithmetic at their price, with two SWAPs. A layer's level
178 to between 161 and 164. The whole call +3,578, now +3,052, and with
all of these between -460 and +100 (estimated): level with the
verifier, not ahead of it.

## A hash's stores as each value is made

A hash of parts stored its parts at the hash's own node (`hash_of`),
and a hash of whole words its words: each word lay on the stack from
the node that made it until then, under whatever was computed between,
and was dug out at the hash. Now each such store runs right after the
node that makes the last value it reads (`stores_early`, in
`structured.rs`, over what `Builder::stores` names). The rules, all in
the optimizer:

- A store goes no further back than the last node before its hash that
  writes or reads such memory (`Builder::writes`: another hash, a call
  or a loop, the stores made ahead of a `HashAt`, the first call of a
  hash that calls write into), a branch or a requirement's node. So it
  runs on the same ways through the code as before, and memory holds at
  each hash what it held.
- The stores of one hash keep the order `hash_of` gave them, one that
  runs over what another is to hold coming first: once one waits at the
  hash, those after it wait too.
- It is done in each region of the kernel and in each loop's body, a
  turn being one stretch that runs in order. No store crosses a loop's
  head: what is in memory when a turn starts (`pre`) is never due.
- A hash of whole words makes one operation a word, where it made one
  for all, so that each may move.
- Left as they were: a hash of two words a bit puts in order
  (`HashAt`), whose stores are ahead of the bit already (tried: the
  Merkle loops do not change and `stepAt` changes bytes at the same
  gas), and a hash that calls write into (`Fed`).

The checker needs nothing: its memory is the writes made, in the order
they are made, and KECCAK256 reads what the latest hold. `Check.lean`,
`Sound.lean` and `Gen.lean` are as they were.

It is put in without a condition: of the 54 codes the directories
build five change and 49 are the same bytes, and of the five no way
through any layout is dearer in the model (`<name>.gas`, held to every
call of `evmrun diff`):

| Code | Size | Costlier path | A turn | Reverts, a branch's ways |
|---|---|---|---|---|
| `verify` (`sphincs`) | 3,881 to 3,844 B | 99,976 to 98,976 | | the eight reverts and the savings of the four tables' ways as they were |
| `climb8` (`tests/hash`) | 537 to 530 B | 1,459 to 1,433 | | |
| `climb` (`tests/hash`), each form | by1 175 to 172 B, by4 519 to 509, by8 783 to 765 | by1 357 to 348, by4 1,270 to 1,238, by8 2,041 to 1,986 | by1 224 to 214; by4 813 to 788 and 227 to 220; by8 1,584 to 1,536 and 227 to 220 | |
| `two-hashes` (`tests/control`) | 45 to 44 B | 183 to 180 | | |
| `hash-rounds` (`tests/control`) | 664 B | 440 | 147 | the revert 34 + 4; other bytes, the same gas |

`chain3`, `pair`, `step-at`, the Merkle loops (Solady's 2,338 and 4,322
at 16 and 32 levels beside 1,773 and 3,397, and 1,934 and 3,558
checked, before and after) and the codes that land results are the
same bytes.

One call does get dearer, by the rule that chooses a loop's form and
not by a layout. Every form of `climb` is cheaper than it was, a turn
as written by 10 and a turn of four by 25, and the rule (gas at 16
turns over 500 calls, 200 a byte) now prices the form as written at
1,759,900 below four at a time at 1,760,800, where it was 1,815,500
above 1,811,800. So `climb` is kept a turn at a time, 172 B for 519.
Measured (`evmrun gas`), by levels, the code kept before, the one kept
now and the verifier's statements by solc:

| Levels | Before, by four | Now, as written | The statements |
|---|---|---|---|
| 0 | 227 | 131 | 381 |
| 1 | 457 | 348 | 658 |
| 4 | 1,043 | 990 | 1,489 |
| 8 | 1,856 | 1,846 | 2,597 |
| 11 | 2,537 | 2,488 | |
| 12 | 2,669 | 2,702 | 3,705 |
| 16 | 3,482 | 3,558 | 4,813 |
| 24 | 5,108 | 5,270 | 7,029 |

Cheaper to 11 levels and dearer from 12, by 76 at 16 and 162 at 24, for
347 bytes less.

The verifier's first known answer, by `evmrun stretches` at each of the
466 hashes:

| Stretch | Verifier | Before | After |
|---|---|---|---|
| entry and digest (2 hashes) | 522 | 503 | 503 |
| FORS tree 0's leaf, with the trees' entry | 558 | 699 | 696 |
| FORS leaves of trees 1 to 23 | 7,062 | 6,931 | 6,862 |
| FORS levels of tree 0 (9) | 1,224 | 1,343 | 1,310 |
| FORS level 1 of trees 1 to 23 (23) | 3,151 | 3,404 | 3,312 |
| FORS levels 2 to 9 of trees 1 to 23 (184) | 25,001 | 27,485 | 26,818 |
| bottom encoding | 386 | 323 | 323 |
| middle and top encodings | 343 | 392 | 371 |
| chain steps (192) | 31,154 | 30,446 | 30,454 |
| a layer's leaf hash (3) | 819 | 948 | 948 |
| a layer's first level (3) | 492 | 852 | 825 |
| a layer's levels 2 to 8 (21) | 3,402 | 3,732 | 3,645 |
| the top layer's levels 9 and 10 | 316 | 403 | 398 |
| after the last hash | 28 | 71 | 67 |
| all | 74,458 | 77,532 | 76,532 |

By unit (`make -C examples/sphincs gas`): a FORS tree 1,645 to 1,609
beside 1,531; a layer's first level 205 to 196 and a level after it 178
to 173, beside 164; the sum of an encoding's digits 79 beside 99, the
64 steps 10,075 beside 10,248 and the hash of their ends 316 beside
273, as they were. The six known answers 77,439 to 76,439 on average
(the verifier 74,387: 2.8% more, from 4.1%), the 200 signed 76,446,
the 4,800 changed 79,836; each revert as it was (53, 82, 114, 149,
187, 275, 328). The copy kept is now the shared one without the sums
at once in its bodies, so `verify.ir` and `verify.facts` differ too.

The tamper files of the three directories were made again: 30 files,
481 runs refused and 40 honest tables, as before but for
`ClimbFactsTamper` (26 to 21, the kernel as written being smaller) and
`VerifyFactsTamper` (43 to 41, the other copy). The cases that only
the rules on bytes of memory refuse (`byteMutants`, `storeMutants`:
`Climb8Tamper` 34, `Chain3Tamper` 12, `VerifyTamper` 4, `StepAtTamper`,
`PairTamper`) are as many and each is refused.

The estimate made before measuring (6 a FORS level, 12 to 14 a layer's
level, 1,600 in all) was too high: 4, 5 and 1,000.

## A last read moved and not copied

The search for one operation's operands stops a few moves past the
first arrangement it finds, and a DUP of a value read for the last time
is one move: the arrangement that swaps it up and leaves no dead copy
is often never seen. So a build is made once more with that search made
twice at each operation, the second time with no copy of such a value,
and both sets of arrangements given to the beam (`Options::strict`,
`codegen::stricter`). It is a second build and no rule of the search:
put in the search as given, 10 of 54 codes were dearer some way through
(the table below). It is kept as a build at deeper swaps is: where it
is cheaper by gas over `--runs` calls plus 200 a byte and no way
through the code is dearer in the model (`nowhere_dearer`), and for a
kernel in a straight line where it is cheaper and its gas no more.

- It is tried of the copy that is kept alone, after the builds at
  deeper swaps, and of each build of a kernel in a straight line.
- Not at a call of more than four arguments: the search without a copy
  goes there as deep as a call's may (for the verifier 37 of its 64
  million layouts, for 25 gas more of the 55).
- The limit is on work, the stack layouts looked at (`WORK`), so a build
  is the same on any machine: the second search does two to three times
  the first's, may do four times, and is not tried where the first
  looked at more than `--again N` million layouts, 20 unless given.

What it costs, each directory's builds with the binary before and the
one after, one after the other and nothing else running, in seconds of
processor time (`adder lean` alone, as `regen` runs it):

| Directory | Before | After, 20 | At 50 |
|---|---|---|---|
| `tests/straight` | 7.8 | 9.2 | not timed (2.6 times the work) |
| `tests/control` | 9.5 | 15.5 | |
| `tests/hash` | 64.9 | 99.2 | |
| `math` | 20.0 | 22.4 | |
| `algebra` | 5.8 | 7.7 | |
| `calldata` | 212.0 | 206.6 | |
| `merkle` | 190.7 | 194.2 | |
| `babyjubjub` | 11.6 | 15.9 | |
| `starknet` | 32.5 | 36.1 | 62.8 |
| `poseidon2` | 21.5 | 21.7 | 54.0 |
| `poseidon` | 94.6 | 107.0 | 163.7 |
| `sphincs` | 24.4 | 32.8 | |
| all | 695 | 769 | |

With no limit and every copy tried, the directories took 1.3 to 4.2
times as long (built four at a time, so less exact). At 20 million
none takes more than 1.62 times (`tests/control`), and at 50 million
`poseidon2` takes 2.5 times, and `tests/straight` by its work 2.6
times for nothing. So the limit is 20, and two examples raise it for
themselves:

| Code | Costlier path | Size | |
|---|---|---|---|
| `verify` (`sphincs`) | 98,976 to 98,946 | 3,844 to 3,843 B | kept |
| `climb8` (`tests/hash`) | 1,433 to 1,432 | 530 B | kept |
| `t3` (`poseidon`) | 11,922 to 11,658 | 13,287 to 13,199 B | its search looks at 48 million layouts: kept by `--again 50` in the example's Makefile, 1.73 times its builds' time |
| `sponge` (`poseidon2`) | 26,682 to 26,502 | 6,593 to 6,544 B | 45 million layouts: kept by `--again 50` in the example's Makefile, 2.5 times its builds' time, which is the one directory past twice (taken on 2026-12-07, by decision) |

No way through any of the four kept is dearer: the verifier's eight
reverts and its tables' ways are as they were, and the sponge's revert;
its side of one permutation goes from 13,284 less than the costlier
path to 13,194. The other 50 codes are the same bytes. T3 is then 11,658 gas called directly beside the
library's 18,049 as deployed, and 15,100 beside 21,491 through the
Solidity contract that hashes with it (`evmrun gas`); the sponge is
13,308 for two inputs beside the Huff contract's 14,869, and 16,450
beside 17,942 each behind a Solidity contract.

The verifier's first known answer goes from 76,532 to 76,502
(`evmrun stretches`): a layer's levels 2 to 8 from 3,645 to 3,615, the
first of a layer's levels 825 to 822, the top's last two 398 to 396,
tree 0's leaf 696 to 693, and what follows the last hash 67 to 73. The
six known answers 76,409 on average, the 200 signed 76,416, the 4,800
changed 79,806.

Tried first, before the early stores, as the search itself, with every
directory's codes built and compared by the model's costlier path:

| Code | Gas | Size | Dearer |
|---|---|---|---|
| `verify` (`sphincs`) | 99,976 to 99,840 | 3,881 to 3,855 B | |
| `t3` (`poseidon`) | 11,922 to 11,658 | 13,287 to 13,199 B | |
| `sponge` (`poseidon2`) | 26,682 to 26,502 | 6,593 to 6,544 B | |
| `gf128` (`math`) | 1,291 to 1,279 | 608 to 605 B | |
| `key-require` (`babyjubjub`) | 768 to 765 | 322 to 321 B | a revert, 176 to 185 |
| `horner` (`calldata`) | 455 to 469 | 236 to 241 B | a turn of four, 75 to 84 |
| `horner-checked` | 611 to 631 | 321 to 328 B | turns 211 to 213, 75 to 84 |
| `verify`, `verify-checked` (`merkle`) | 676 to 681, 837 to 842 | 247 to 249, 333 to 335 B | a turn 121 to 127 |
| `mix` (`tests/straight`) | 915 to 927 | 797 to 801 B | the call |
| `muldiv`, `muldiv-plain` (`math`) | 418 to 419 | 152 B | the long division |
| `ext4`, `packed4` (`algebra`) | 472 to 473, 457 to 458 | 150 to 151, 196 B | the call |

`gf128` keeps its build at deeper swaps, 1,291, which the second build
does not better as a build of its own. Two cheaper forms of the second
search were measured and are not used, each losing what it was for:
stopped at its first arrangement, or not made where the search as given
finds an arrangement that leaves no copy, T3 does not change and the
sponge gains 4 gas of the 180.

## What remains at a level, by instruction

Measured on 2026-12-07 with the two sections above built, on the
verifier's first known answer: each stretch between two hashes listed
instruction by instruction in both codes (`evmrun trace`, and the copy
of the runner outside the repository that prints `split`'s classes for
a stretch). Nothing here is built.

A level of a FORS tree, the second of tree 1 (levels 2 to 8 are the
same instructions; the first is 144 with a shift by zero, the ninth 151
with the root's store):

| What | Here | Gas | The verifier | Gas |
|---|---|---|---|---|
| the bit, and the place it chooses | `DUP6 PUSH1 SHR PUSH1 AND`, `PUSH1 SHL PUSH1 ADD` | 27 | `DUP2 DUP10 PUSH1 SHL AND PUSH1 ADD` | 21 |
| the address's word, stored | `DUP4 PUSH1 SHR PUSH3 AND PUSH4 OR DUP7 OR PUSH0 MSTORE` | 32 | `PUSH4 PUSH3 DUP7 PUSH1 SHR AND DUP6 OR OR PUSH0 MSTORE` | 32 |
| the node, stored at the place | `DUP3 DUP2 MSTORE`, and `SWAP3 POP` for the copy left | 14 | `SWAP1`, `DUP2 MSTORE` | 9 |
| the sibling, copied beside it | `PUSH1 DUP7 ADD`, `PUSH1 XOR PUSH1 CALLDATACOPY` | 24 | `DUP2 PUSH1 DUP8 ADD SWAP2 XOR CALLDATACOPY` | 24 |
| the hash | `PUSH1 PUSH1 KECCAK256` | 48 | `DUP3 PUSH1 PUSH1 KECCAK256` | 51 |
| all | | 145 | | 137 |

A level of a layer's tree, the second of the bottom layer (the levels
after it are 172, the second 170):

| What | Here | Gas | The verifier | Gas |
|---|---|---|---|---|
| the bit, and the place it chooses | `PUSH1 DUP6 AND`, `PUSH1 SHL PUSH1 ADD` | 21 | `DUP2 DUP6 PUSH1 SHL AND PUSH1 ADD` | 21 |
| the index halved | `PUSH1 SHR` | 6 | none: its fields are cut from the leaf's index | 0 |
| the address's word, stored | `PUSH1 DUP2 AND PUSH1 SHL DUP2 PUSH1 SHR PUSH1 SHL OR PUSH4 OR DUP6 OR PUSH0 MSTORE` | 50 | `PUSH4 PUSH6 NOT DUP5 PUSH1 SHL AND PUSH1 PUSH1 SHL DUP6 PUSH1 SHL AND OR DUP6 OR OR PUSH0 MSTORE` | 59 |
| the node, stored at the place | `DUP7 DUP2 MSTORE`, and `SWAP6 POP` for the copy left | 14 | `SWAP1 DUP2 MSTORE` | 9 |
| the sibling, copied beside it | `PUSH1 ADD`, `PUSH1 XOR DUP2 PUSH1 SWAP2 CALLDATACOPY` | 27 | `DUP2 PUSH2 DUP5 ADD SWAP2 XOR CALLDATACOPY` | 24 |
| the index and the bit, moved | `SWAP5`, `SWAP5` | 6 | | 0 |
| the hash | `PUSH1 PUSH1 KECCAK256` | 48 | `DUP2 PUSH1 PUSH1 KECCAK256` | 51 |
| all | | 172 | | 164 |

What the 8 gas of each are:

- A word that is 0 or a power of two taken as the bit that chooses a
  place (`Check.lean`: a case of `placesOf` and `evalAt`) is the 6 of
  a FORS level's first row, and 5 at a tree's first level, where the
  shift by zero goes too: 24 times 5 and 192 times 6, 1,272 gas a call,
  counted from the instructions and not built. At a layer's level it is
  nothing: the bit there is the index's lowest and both codes take 21.
- The node is copied for its last read and the copy dropped, 5 a level
  in both kinds (216 and 26 levels, 1,210 gas): the node is the hash
  just made, on top of the stack; the code here builds the address's
  word above it and then reaches under for it, where the verifier
  computes the place first and swaps once. The second search of the
  section above does not find this: it arranges the operands of one
  operation and the order of operations is the kernel's. A way, not
  tried: the stores made ahead of such a hash before the address's
  word and not after. No rule of the checker.
- At a layer's level two SWAP5 more, of the same kind (6, 156 a call),
  and 3 in the copy, against 3 less in the address's arithmetic. The
  verifier's hash is 3 more in both tables: a DUP of what it keeps for
  the next level.

With the bit's rule a FORS level would be 139 beside 137 and the call
about 75,230 beside 74,458 (estimated).

FORS tree 0's leaf, with the trees' entry, 693 beside 558: one MSTORE
there costs 210, the first write at offset 2,208. The code here touches 3,072 bytes of memory in the call
(96 words, 306 gas of expansion, the model's `memory 306`) and the
verifier 1,184 (37 words, 113 gas): 193 gas a call more, and 207 of
the 306 are paid at that store. Without them the stretch is 486
beside 558. Each hash that calls write into
has bytes of its own, one after another (`Builder::feed`), and what is
kept in memory lies above them; the verifier's 37 words are fewer than
the 26 of the FORS roots and the 33 of a layer's chain ends together,
so it writes the two over the same bytes. A way, not tried:
hashes that are not alive together given the same bytes. The checker
follows the writes made and has no rule for where they are; up to 193
gas a call (estimated).

After the last hash, 73 beside 28: six values dropped before
`accepts` returns (six SWAPs and six POPs, 30, where the verifier has
one SWAP), three ANDs more (9: the three encodings' sums are tested
here, where the verifier has returned at each), `PUSH16 NOT AND` for a
mask where the verifier has it on the stack (6), a DUP (3). The drops
are a function's exit, which `accepts` written out of its function
would not have; that form is dearer elsewhere (below).

## Where the verifier's gas stands

The work on the verifier's gas stops here (2026-12-07). The order of
the last stages followed the instructions of this one code, and the
tool has no figure yet on a function it has not seen: what comes next
is measured on functions held out, not on this one.

As it is, on the six known answers 76,913 gas beside the verifier's
74,387, 3.4% more, in 3,850 B beside 12,395; on the first, 77,006
beside 74,458, by stretch (`evmrun stretches` at each of the 466
hashes):

| Stretch | Verifier | Here | More |
|---|---|---|---|
| entry and digest (2 hashes) | 522 | 503 | -19 |
| FORS tree 0's leaf, with the trees' entry | 558 | 693 | 135 |
| FORS leaves of trees 1 to 23 | 7,062 | 6,864 | -198 |
| FORS levels of tree 0 (9) | 1,224 | 1,331 | 107 |
| FORS level 1 of trees 1 to 23 (23) | 3,151 | 3,381 | 230 |
| FORS levels 2 to 9 of trees 1 to 23 (184) | 25,001 | 27,232 | 2,231 |
| bottom encoding | 386 | 323 | -63 |
| middle and top encodings | 343 | 371 | 28 |
| chain steps (192) | 31,154 | 30,454 | -700 |
| a layer's leaf hash (3) | 819 | 948 | 129 |
| a layer's first level (3) | 492 | 822 | 330 |
| a layer's levels 2 to 8 (21) | 3,402 | 3,615 | 213 |
| the top layer's levels 9 and 10 | 316 | 396 | 80 |
| after the last hash | 28 | 73 | 45 |
| all | 74,458 | 77,006 | 2,548 |

Not done, with what each is worth and where it is recorded:

| Not done | Worth | How known | Needs |
|---|---|---|---|
| a word that is 0 or a power of two as the bit that chooses a place | 1,272 | counted from the instructions | a case of `Check.lean`, its proof, a mutant |
| the node stored before the address's word, with no copy left | up to 1,210 | counted, not tried | the optimizer's order |
| hashes that are not alive together given the same bytes | up to 193 | from the memory each code touches | `Builder::feed` |
| a layer's two SWAP5 | 156 | counted | the same order |
| a layer's levels from the leaf's index | 63 | measured | the source rewritten |
| a shift and a mask read as one | 78 | estimated | the source, or `Refine.lean` |
| a layer's first level (198 beside 164) and the top's last two (396 beside 316) | 182 is the difference; what a rule would gain of it is not measured | measured | memory a function wrote known after its call, a rule of `Check.lean`, or the source |
| `accepts` out of its function | 30 after the last hash; every revert 18 to 21 dearer | measured | constants pushed late, which three other codes pay for |
| the order of what nothing else orders, taken from the source | 504 | measured (below) | the optimizer's order |
| a refused signature answered at the first encoding that is no codeword | 77,006 to 83,257 where the verifier takes 38,047 to 74,458 | measured | the source: it computes every layer |

A defect of the optimizer, measured and left: the order of two lines
of the source changes the code. `forsLevel` names its bit, then the
sibling, then the address's fields, as the scheme reads. With the
sibling named before the bit, and nothing else changed, the code is
3,843 B for 3,850 and 504 gas less on each of the six known answers
(76,409 on average for 76,913, 2.7% over the verifier's for 3.4%): a
FORS level is 144 or 145 gas at levels 1 to 8 for 147 or 148 and 151
at the ninth for 148, a tree 1,609 for 1,630. Nothing orders the two
but the source: neither reads the other, and both are read by the
hash's two parts and by nothing else. The optimizer takes the order
of such values from the order they are written in and tries no other,
so a function that says the same thing costs 504 gas more or less by
how it was typed. The source
read the sibling first from the stage that measured the orders (above:
a level of a tree) until 2026-12-07, when the line went back: a source
is not rewritten for gas, and the 504 are the optimizer's to find. The
table of orders there is what a fix has to reach: of seven orders of
`level` and `forsLevel` the mean runs from 77,439 to 78,774 as the
tool was then.

The sections from "A level of a tree" to "What remains at a level",
and the one after this, were measured while `forsLevel` read the
sibling first: their figures of a FORS level, of a tree and of the
whole call are of that code, 3 less a level at levels 1 to 8, 3 more
at the ninth, 21 less a tree and 504 less a call than the code now.
What they say a way would gain is counted on instructions the two
codes share and was not measured again.

## Measured on 2026-12-07 and not built

Each of these was built outside the repository and run; none is in the
tool. The figures are of the verifier's first known answer unless said,
with `evmrun stretches`, and of every artifact's model (`<name>.gas`)
where a table lists artifacts.

### `accepts` written out of its function

`verify` calls `accepts`, a function of its own. Written out in `verify`
(before the sibling was read first: the function form was then 3,888 B
and 78,036 gas): 3,878 B, an accepted call 78,014, the known answers
77,921 on average for 77,943. The stretch after the last hash goes from
71 to 40 and the entry from 503 to 479; the middle and top encodings go
from 392 to 417. Every revert costs more, since seven instructions that
push constants kept on the stack (`2 * 2^248` and four masks) now come
before the checks, where the function pushed them after:

| A call that reverts | Verifier | As a function | Written out |
|---|---|---|---|
| the decoder's five | 125, 171, 201, 238, 271 | 53, 82, 114, 149, 187 | 74, 103, 135, 170, 208 |
| `Error("Invalid sig length")` | 367 | 275 | 293 |
| `Error("Invalid public key")` | 401 | 328 | 346 |
| a call of three bytes | 47 | 53 | 74 |

18 to 21 gas a revert, so it was not taken. A layout that avoids it,
about 15 lines of `structured.rs`: the constants no requirement reads
are pushed after the last requirement. With it 3,860 B, every revert
at the function form's price, an accepted call 77,971. What it does to
the other artifacts was measured afterwards (the last section here):
three are dearer where they return, so it is not put in.

### Where a layer's first level and the top's last two cost more

Split with the copy of the runner that prints `split`'s classes for a
stretch (computing / copies no layout avoids / SWAP, POP and other
copies):

| Stretch | Verifier | Here |
|---|---|---|
| a layer's first level | 164 = 96 / 62 / 6 | 284 = 134 / 95 / 55 |
| a layer's level 2 to 8 | 164 = 96 / 62 / 6 | 178 = 93 / 62 / 23 |
| the top's level 9 | 167 = 96 / 65 / 6 | 225 = 102 / 71 / 43, and 9 of a return |
| the top's level 10 | 149 = 96 / 41 / 12 | 178 = 93 / 53 / 32 |
| the bottom encoding | 386 = 252 / 68 / 31, 26 of jumps, 9 of a call | 323 = 244 / 50 / 20, 9 of a call |
| the middle encoding | 173 = 84 / 62 / 18, 9 | 186 = 90 / 68 / 19, 9 |
| the top encoding | 170 = 87 / 59 / 15, 9 | 206 = 93 / 68 / 36, 9 |
| from an encoding to the first step's hash | 400 and 467 | 310 and 367 |

- The sum of an encoding's digits is 79 of a first level here (35 / 30 /
  14), and its comparison 6 more where the function of eight levels
  returns. The verifier sums them right after the encoding's hash, which
  is the stretch that ends at the first step's hash: 90 (38 / 39, and 13
  of a JUMPI). So the sum is no dearer here; it lies in another stretch,
  and the verifier's chain steps carry 270 of it.
- `make -C examples/sphincs gas` now prints the sum as a unit of its
  own, cut by opcodes (`evmrun stretches`, `<n>+<opcode>+...`): 99 for
  the verifier, from the JUMPDEST its hash returns to up to the JUMPI
  that tests the sum, which is the 90 above and three SWAPs; 79 here,
  with the test (6) where the eight levels end. The 64 steps without
  it are 10,248 for 10,075, and a first level 164 for 205.
- The rest of a first level is 205 for a later level's 178: the word of
  the address that every level of the layer shares is made (an OR, 6)
  and stored at 32 (9), where the later levels find it, and 12 more of
  SWAP and POP.
- Level 9 holds the return of the function of eight levels and the
  comparison of the digits' sum (23, where the verifier's return is 12
  and lies in its encoding's stretch), that word made and stored again
  (15: the function's own is not its caller's, and memory after a call
  is not known), and 9 more of moves. Level 10 is a level like the
  others; the verifier's last is 15 less than its others, with nothing
  to keep for a next.
- The 377 of the two stretches beyond 14 a level: 237 the digits' sums,
  81 the first levels' rest, 47 level 9, 15 the verifier's cheaper last
  level, less 3.

What would make them cheaper: nothing for the sum; level 9's word made
again (15, once a call) needs the memory a function wrote to be known
after the call, a rule of `Check.lean`, or the ten levels in one
function, which is the source's to say; the moves are what the two
measurements below gain (27 and 9 at the three first levels, 5 and 2
at the top's two).

### Constants no requirement reads, pushed after the last requirement

A kernel's constants kept on the stack are pushed before its first
operation, so every revert pays for all of them. Tried on 2026-12-07,
on the tree with the two sections above built: those that nothing up to
the last requirement reads are pushed after it is tested (about 15
lines outside the repository, where the kernel's own region has
requirements and no jump by a table). Every directory's codes built
both ways and compared by each line of the model (`<name>.gas`):

| Code | Costlier path | A turn, a side | Reverts |
|---|---|---|---|
| `horner-checked` (`calldata`) | 611 to 614 | a turn of four 211 to 214; the turn of one 75 | 32, 58, 87, 125, 154, 200 to 23, 49, 78, 116, 145, 191 |
| `verify-checked` (`merkle`) | 837 to 843 | turns 406 and 121 | 29, 55, 84, 122, 151, 197 to 23, 49, 78, 116, 145, 191 |
| `sponge` (`poseidon2`) | 26,682 to 26,685 | the side of one permutation 13,284 to 13,287 | 55 to 40 |
| `gold-rounds`, `hash-rounds`, `rounds-plain` (`tests/control`) | 316, 440, 412 | turns 112, 147, 110 | 37, 34, 37 to 28 |
| `checked` (`math`) | not laid out: no arrangement within reach | | |

Three codes are dearer where they return, by 3 to 6 gas: a constant
pushed late lies above what was computed before it, and is dug for.
`checked` does not build, and the four codes built after it in its
directory were not measured. The other 43, the verifier among them,
are the same bytes: its own region jumps by a table, so the rule does
not reach it as it is. So it is not put in, and `accepts` stays a
function: written out, the verifier's reverts are dearer without this
(`accepts` written out, above).

### A side of a branch that holds no code

[Stage c-5](../archive/codegen-c5.md) handles a single-use `ISZERO` immediately
before the branch when the entire fall-through is a jump to the join.
Removing that `ISZERO` lets the other arm fall through, saving 14 gas
on the empty side, 4 on the active side and 6 bytes. The original
experiment below concerns a test that would need an *extra* `ISZERO`.

In the original layout a side of a branch that computes nothing still
pays a jump: where it is the side not taken, `PUSH2 JUMP` over the
other (11 gas) and the JUMPDEST it lands on.

- Where it happens. No JUMPI of the 56 codes under `examples/` and
  `tests/` has a side without code, taken or not (a scan of each code:
  the bytes after a JUMPI and after the place it goes to). A side whose
  region holds no operation, which many have, still pushes a constant
  or drops what only the other side read. The one code with such sides
  is the held-out tick, 20 of its 24 JUMPIs, each the side not taken:
  `PUSH1 bit DUP3 AND PUSH2 JUMPI`, then `PUSH2 JUMP` on a clear bit
  and `PUSH16 MUL PUSH1 SHR` at a JUMPDEST on a set one, 34 and 38 gas
  (`evmrun trace`).
- The side taken computes nothing. The JUMPI goes to the place the
  sides meet and the other side falls into it. `cforkVal` asks nothing
  of where a JUMPI goes and the generator follows a side of no steps
  (`.seg` of 0), so by reading this is the optimizer alone, 50 to 80
  lines of `structured.rs` (the scratch form is about 50 lines for both
  cases, without the cost marks and without steering the layout so the
  value lies on top). Not run through the checker: no code has the
  shape.
- The side not taken computes nothing. The test is turned round: ISZERO
  before the JUMPI, which then goes to the place they meet, and the
  side that computes falls through. Three layouts of one step of the
  tick, none below the others on both paths:

  | | clear bit | set bit |
  |---|---|---|
  | as laid out | 34 | 38 |
  | ISZERO, the JUMPI to the join | 26 | 40 |
  | the side that computes set apart (`--fall-cheap 1`) | 23 | 49 |

  The checker need not change if the kernel of words has the turned
  branch: a node `iszero c` and `ite (iszero c) y x` for the source's
  `ite c x y`. The JUMPI is then a branch on a node as any other
  (`forkValOk`), the join reads its slots as that `ite` (`chooseOk`),
  and what is left is the upper check: a rule beside `ruleOk` that
  takes `ite n y x`, with `n` an ISZERO of a node that is exactly the
  source's condition, for the source's `ite`. Estimated, from the two
  `ite` cases of `rule_sound` (27 lines each) and `convOk`: 55 to 70
  lines of `Refine.lean`, none of `Check.lean` or `Sound.lean`, up to
  10 of `Gen.lean` (a tamper case), 80 to 130 of the optimizer (the
  layout, and the node and the fact in `words.rs`). The other way, a
  rule in `Check.lean` that reads a JUMPI on `iszero x` as one on `x`
  with the sides exchanged, is about 8 lines there, 60 to 80 in
  `Sound.lean` and `Frame.lean` (four theorems beside `forkVal_sound`,
  `forkVal_to`, `forkVal_at`, `forkVal_in`) and 30 in `Gen.lean`, and a
  rule of `Check.lean` needs two users.
- Measured, with the optimizer changed in a scratch copy (both cases,
  taken where the value already lies on top) and the tick built from
  its graph, 5,000 ticks in range agreeing with the library:

  | | tick 0 | mean in range | tick 524287, 19 bits | tick 887272 | size | model |
  |---|---|---|---|---|---|---|
  | v3-core, behind its entry | 804 | 1,123 | 1,437 | 1,196 | 1,024 B | |
  | v4-core, behind its entry | 725 | 1,024 | 1,326 | 1,073 | 918 B | |
  | as laid out | 861 | 900 | 934 | 912 | 848 B | 948 |
  | `--fall-cheap 1` | 630 | 888 | 1,121 | 923 | 848 B | |
  | ISZERO, the JUMPI to the join | 701 | 834 | 964 | 862 | 768 B | 988 |

  Ours are called directly and the libraries behind an entry of 185,
  as in `testing.md`. The checker has not seen the scratch code.
- What changes elsewhere: nothing. Every artifact of `examples/` and
  `tests/` rebuilt with the scratch optimizer, for the first case and
  for both: 296 files of 296 the same each time. So no path there gets
  dearer and none gains.
- By the rules: the second case gains on the tick, the code behind it,
  and on nothing outside it, and the tick's own costliest path gets
  dearer (934 to 964, the model 948 to 988). The first case has no
  user. Neither goes in. If a second function with such sides comes,
  the turned test is the one to build, by the upper check: it has the
  best mean of the three, and what it costs the other path is 2 gas a
  branch where setting the side apart costs 11.

### A stack out of reach in a kernel that branches

Evaluated on 2026-12-07 and not built. `computeSwapStep` with its
requirements hoisted (`testing.md`) is refused at operation 3 of its
shared copy, "no stack arrangement within reach".

- What lies on the stack there (`ADDER_DBG` in a scratch copy of the
  optimizer, which prints the stack with the reads each value has
  left): 18 values, and every one is still to be read. None is dead:
  the copies nothing reads are dropped first since `cleared`.

  | What | Count | Which |
  |---|---|---|
  | calldata words, loaded once and kept | 5 | the two prices, the liquidity, the amount, the fee |
  | computed from them and read on to the end | 5 | `zeroForOne`, `exactIn`, the amount negated, `reachedIn`, the fee left |
  | results of calls already made, each read once, later | 8 | six conditions that wait for the requirements at the end, two values |

- The operation is a call of four operands: a constant and three of
  the calldata words, each read again later and so copied. They lie 8,
  16 and 18 deep, and DUP reaches 16. The calls before it were made
  early for the same reason this one is: a call whose results lie on
  sides of different branches is made before those branches
  (`calls.md`), and its results wait on the stack. The copy as written
  fails one operation later with 21 values.
- A second kernel meets the wall: `getNextSqrtPriceFromInput` as the
  library writes it (nine ends, 15 requirements, 51 choices of which
  31 are on six tests), at operation 92 shared and 126 as written.
- Under `examples/` one source went around it: `accepts` of
  `examples/sphincs` is a function that is called because, with the
  checks of `verify` in the same code, "the words they read stay on
  the stack under what this computes, out of reach" (`Verify.lean`).
  With `computeSwapStep` that is two users, one an example.

The ways, with what each touches. Lines are estimates: for the
optimizer from the places in `structured.rs` that name an operand by
its node without `Builder::emit` (a branch's test, the join of a choice,
a call's operands, a result written at an address, a loop's state:
about nine places), for `Gen.lean` from `commonWrites` and the facts of a branch.

| | Way | Optimizer | `Gen.lean` | `Check.lean`, `Sound.lean` | Lines |
|---|---|---|---|---|---|
| a | values kept in memory in a kernel that branches or calls | every place that reads an operand, and which values to keep | none expected | none | 150 to 250 |
| b | one branch for all the choices of one test | regions and arms by test, not by choice | the facts of a branch with several results | none expected | 120 to 170 |
| c | a calldata word read again where it is needed, not kept | the same places as a, with CALLDATALOAD for MLOAD | none | none | 60 to 120 |
| d | a choice in the middle of a body, joined before what follows (the reader, `reader.md`) | none | none | none; `Expr.lean` and `Read.lean` | 150 to 250 |

- a. `Builder::spilled` stores a value where it is computed and reads
  it by PUSH and MLOAD, and a straight-line kernel has it. The
  checker's rules are already general: a store at a literal address
  is `Seg.word` and a load `lookupWord`. At a join the state's memory
  must be each side's or within it (`memSub` in `chooseOk`), and
  `commonWrites` in `Gen.lean` already keeps what both sides wrote
  alike: a value stored before the branch is in both, and one stored
  on a side is dropped at the join, where nothing reads it, since a
  node of an arm is read only there. A function writes within its
  region (`writesIn`) and a caller's memory outside it is kept over
  the call (`Kept`): the kernel's slots go above what it returns and
  what its hashes take, outside every region, and a function that
  keeps values of its own widens its region by them. What does not
  carry over is which values to keep. A straight-line kernel keeps the
  most read; here the stack is full of words read once, late, and of
  calldata words. Tried in the scratch copy with the restriction
  lifted: keeping the flags moves the failure from operation 3 to 4,
  keeping calldata words and values read once moves it to 6, and with
  a call's operand among them the build breaks at operation 0, since
  a call takes its operands from the stack. So no code was built this
  way. A read costs 6 gas where a DUP costs 3, and a store 6.
- b. Today each choice is a branch of its own: k values chosen by one
  test are k JUMPIs on it, with the values of the first waiting on
  the stack through the others, and a call whose results lie on sides
  of two of them made before all, on every path. In the hoisted
  `computeSwapStep` 32 of 39 choices are on five tests, 22 on one. A
  choice between outcomes is read as this shape (`reader.md`): on
  `sideAsk` of `tests/control` three JUMPIs test one word. Measured
  there, by hand and outside the checker: the same function with one
  branch and each side's requirement inside it is 58 B for 95 B, and
  on the 5,000 calls of each kind the mean is 79 and 72 gas for 145
  and 143 (`evmrun diff` against Solidity's, all agreeing). `mulDiv`
  alone as the library writes it is 189 B and 476 gas on the costlier
  path by the model, and 152 B and 407 with its requirement hoisted:
  what the three branches cost over one. Pairs chosen by a bit for a
  hash (`examples/merkle`, `examples/sphincs`) are not this: they are
  a store placed by the bit (`HashPair`), with no branch.
- c. A calldata word costs PUSH and CALLDATALOAD, 6 gas, each time it
  is read, where a copy costs 3; the checker reads
  one at a literal offset already. It frees five of the 18 slots, and
  at operation 3 the three operands out of reach are then loads. No
  rule of memory is involved. Not tried: the same places of the
  optimizer as a.
- d. With requirements where the library has them, the six conditions
  do not wait. The whole function written so is read as 30,600 ends
  (`testing.md`): a choice is the last thing of a body. Joining the
  sides before what follows them needs a form of `Prog` whose meaning
  is still the function's `if`, and `asks_side` with what follows in
  the place of its `X`.
- Order, were they built: b first, since it is what a choice between
  outcomes and a function that calls on a side both pay today, and it
  takes values off the stack without a rule of memory; then c, the
  smallest; a only if a kernel still does not build.

### After b, and c tried: the stack is full of what is computed

On 2026-12-07, with b in (`26acfc5`, "One branch for the choices of
one test" above), the two kernels were built again, sources as they
were: both are refused at the same operations (`testing.md` has the
pieces before and after). Then c was written and tried, and taken out
of the tree again.

- What was written. An immediate of an operation was a number pushed
  or a word kept in memory (`Op::places`); it is now also a calldata
  word, read by a PUSH of its offset and CALLDATALOAD (`Kept::Data`),
  at 5 or 6 gas where a copy is 3. A layout `again` gives every
  calldata word so whose readers all take their operands through
  `Builder::emit` (an operation of one instruction, a call, a word
  returned) or are a choice it is a side of; a word that a test, a
  requirement, a hash or a function's result reads stays loaded once
  and kept, and a kernel with a loop keeps them all. It is tried only
  where nothing else is laid out, in each of the layouts there are,
  the cheapest kept. 107 lines added and 27 taken out of `codegen.rs`
  and `structured.rs`; `Gen.lean`, `Check.lean` and `Sound.lean` not
  touched.
- The checker follows it as it is. A probe written for it, twenty
  words each read twice with a requirement between and a choice at
  the end: its shared copy is refused without c (operation 38) and
  with c is 223 B and 452 gas (`adder lean` 12.6 s and 13.1 s); the
  proof file `Gen` writes for that
  code is checked in 2.0 s and 1.58 GB, and 2,000 calls in revm are
  each at the model's price (`evmrun cost`).
- What it gave the three functions that meet the wall: none is laid
  out. Where each stops, with what lies on the stack there (a print
  added for the trial and taken out):

  | | Without c | With c | On the stack where it stops |
  |---|---|---|---|
  | `computeSwapStep`, requirements hoisted | operation 3 (shared), 4 (as written) | operation 2 of the layout with words read again | 17 values, none a calldata word: three computed first and read to the end, nine results of calls and five computed from them, twelve of the fourteen read once more. The call's operand is the lowest, 17 deep |
  | `getNextSqrtPriceFromInput` as its library writes it | 92, 126 | 100 | 21 values, one a calldata word that is kept; and the operation is a branch on a calldata word as it is, which no layout loaded (`calls.md`: built on 2026-12-08, and this piece is laid out since) |
  | B, the verifier's relations written out (`testing.md`) | 23 | 124 | 25 values: the modulus twice, 17 values each read once more, later |

- Why it changes so little: the copy as written already reads a word
  where each reader stands. There every occurrence of a word is a
  node of its own, loaded where its reader is: the probe's code has
  43 CALLDATALOADs from the old binary and from the new, 224 B and
  455 gas as written against 223 B and 452 shared with c. So c is the
  shared copy's way to what the other copy had, and the wall was not
  the five words: with them gone the next operation meets what is
  computed and waits. The estimate above ("at operation 3 the three
  operands out of reach are then loads") was right about operation 3
  and said nothing of the next.
- The artifacts with it: all 58 codes of the `regen` targets come out
  as the bytes kept (`cmp` of each), as they must where each was laid
  out without it. A kernel that is refused takes longer to be: B
  written out about 364 s for 186, the hoisted function 60 s for 45.
- Not put in. A change that widens what builds goes in when a
  held-out function needs it, and none is laid out by it. The change
  is `.context/heldout/swapstep/read-again.patch`, against `26acfc5`.
  Decided so the same day: c stays out and the patch stays where it
  is. The choice of one test in a region inside (below) and d are put
  off: both are for `computeSwapStep`, and a function of that size has
  nothing to gain as a contract of its own. The next wall taken is
  B's, and it was not this one: "Each operation where it is first
  needed" above. The row of B in the table is of its shared copy.
- What the stack holds, and what would take it off, not built and not
  counted:
  - The results of calls made before the branches their results lie
    on. In the hoisted function a call returns a value and a
    condition; the value is chosen by a test in the kernel's own
    region and the condition by the same test inside a side of
    another branch. One branch for the choices of one test takes the
    choices of one region, so the two are not one branch and both
    calls are made before, on every path. Eight of its twelve calls
    are four such pairs: a path reads one of each pair and both are
    made.
    A choice of the same test in a region inside, whose sides only
    name values, could join the branch outside at no cost: each call
    would then be made on its side, four calls and eight results
    fewer on a path.
  - With requirements where the library has them the conditions do
    not wait at all: d, the reader's join (`reader.md`).
  - Values in memory, a: not done by decision.
- A defect of b seen on the way. Where a member of a group
  has for a side a call's result, and the call is then placed outside
  the side because another of its results is read elsewhere, the
  member stayed in the group though its side now read what is
  computed after the leader. The design says it starts a group of its
  own. The layout was refused ("no stack arrangement within reach" at
  the operation that names the value, the hoisted function's second
  choice on its first test), so no wrong code came of it, and the
  kernel was laid out without b as before.
- Fixed since (2026-12-07). The groups were made from the regions as
  the sides give them, and the calls were placed after. The placing
  is now one function (`settled`), and `grouped` takes its regions
  each time round, as `emit_with` does once the groups stay: a member
  whose side is a call's result made outside reads it there, after
  the leader, and starts a group of its own. Nothing else is changed:
  every other code is the same bytes (below).
  - The case is `pickApart` of `tests/control`: three choices of one
    test, the second between the quotients of two calls whose
    conditions are read whichever side is taken. Before, the shared
    copy's one branch was refused and the copy as written was kept,
    122 B and 284 in the model (its nodes are in another order, and
    the calls come before the first choice); after, the shared copy
    with the first and the third as one branch and the second as its
    own, 114 B and 283. From Solidity's 208 B: 415 and 274 a call on
    any words, 385 and 274 on small ones (`evmrun diff`, 5,000 of
    each, all agreeing).
  - Its two branches test one node and each is dearer on another
    side. The model's costlier path takes the costlier side of each,
    283, and no call does: the dearest is 276. `make cost` says so
    with `path:any`, and each call is held to the way it took. The
    model does not know that two branches test one node; before b
    `pickPair` and `sideAsk` had the same mark for it.
  - Seen in its code and left: each side of the one branch ends in
    `SWAP1 SWAP1` (6 gas a call, 4 B), the two values put in each
    other's place and back where the join wants them as they are.
  - The function it was seen in is refused as before, at the same
    operations (3 and 4, the stack's depth, before any branch).

## Where the first user's `pow` loses to solc (2026-12-08)

Diagnosed and not built: the optimizer is as it was. The function is
`Exp64x64.pow` (`testing.md`: a first user's path), whose code loses to
solc's by 4.7% on random arguments and by up to 48% on a path. Its
source is three folds: `log_2`'s seven steps that find the top bit,
each choosing two values on one test (`lt`); its 57 squarings, each
choosing two values on one test (`big`); and `pow_2`'s 57 steps, each
choosing one value on a bit of the exponent. Every figure is of revm
(Osaka), the baseline the library behind an external function (solc
0.8.34, via-IR, 500 runs), both called directly. A figure of a layout
this optimizer does not give is of a code built by a scratch copy of
it, which agrees with the baseline on the same calls and costs on each
what its model says, and which the checker has not seen.

One call, `x` = 0x123456789abcdef, `y` = 3, `z` = 7, by `evmrun trace`
(each step with its gas), cut before the first squaring and after the
last:

| | Before the squarings | The 57 squarings | After | The call |
|---|---:|---:|---:|---:|
| Gas, solc | 708 | 4,354 | 2,415 | 7,477 |
| Gas, here (loses) | 720 | 4,920 | 2,124 | 7,764 |
| Gas, one branch a test (scratch) | 537 | 3,512 | 2,124 | 6,173 |
| JUMPI, solc | 16 | 57 | 58 | 131 |
| JUMPI, here | 23 | 113 | 58 | 194 |
| JUMP, solc | 5 | 31 | 24 | 60 |
| JUMP, here | 7 | 51 | 34 | 92 |
| SWAP1, solc | 3 | 56 | 49 | 108 |
| SWAP1, here | 12 | 225 | 2 | 239 |

MUL is 81 in both: the same arithmetic is done. The code here wins the
last stage and loses the first two, and all of what it loses is what a
step pays to choose.

- The 63 JUMPIs more. 7 are the seven steps' and 56 the squarings': a
  step's two choices on one test are two branches here and one in
  solc's code. The last squaring's choice of `b` is read by nothing and
  is not there, so 113 is twice 57 less 1. `pow_2` chooses one value a
  step and has the same 58 in both.
- The 32 JUMPs more, 2 and 20 and 10. A branch here is left by a jump
  on the side that computes nothing: two a squaring whose test fails,
  one a clear bit of `pow_2`. solc sets the side that computes apart
  and jumps back from it: one a squaring whose test holds, one a set
  bit.
- Whether one branch for the choices of one test (above) applies. It
  does, and is not kept. The groups form (one home, one test), the
  layout is built, and it is 6,682 B and 6,553 gas in the model where
  the one kept is 7,422 B and 8,169. It is then dropped by
  `no_way_dearer`, which walks every way through both layouts within
  2^20 and 2^24 steps and answers no where it runs out. The kernel has
  121 tests none of which decides another, 2^121 ways: it runs out
  and tells nothing, and the layout that is cheaper on every call made
  is refused for want of a comparison. Under `examples/` and `tests/`
  the walk never runs out: 52 comparisons finish, and the 4 layouts
  dropped there have a way that is dearer.
- SWAP1, twice solc's. In the squarings it is 4 a step: the test is
  copied and lies under the first branch for the second, and `b` and
  `l` take turns on top around the two. With one branch (scratch) 175
  are left, about 3 a step: a side's value takes the choice's name by being
  brought to the top (`arm_end`), so `SWAP1 SWAP1` on the side that
  sets the bit, and a SWAP1 before the other side's JUMP and one after
  the join.
- Why the gas here hardly follows the arguments (5,947 to 7,905 on the
  calls that reach `pow_2`, solc's 4,022 to 9,492). No work is skipped
  by one and done by the other. A step with nothing to do costs solc
  one JUMPI fallen through, and costs this code as much as a step with
  something to do:

  | A step, gas | Nothing to do | Something to do |
  |---|---:|---:|
  | a squaring, solc | 54 | 91 to 97 |
  | a squaring, here | 91 | 83 |
  | a squaring, one branch (scratch) | 57 | 65 |
  | a squaring, one branch and a name taken in place (scratch) | 51 | 59 |
  | a bit of `pow_2`, solc | 23 to 29 | 55 to 61 |
  | a bit of `pow_2`, here | 34 | 38 |

  A squaring whose test fails pays two JUMPIs taken and two JUMPs
  around two sides that compute nothing; a clear bit pays `PUSH2 JUMP`
  and a JUMPDEST over the other side. So this code is ahead where most
  steps have something to do and behind where few have.
- Whether tick 0 (861 for 619, `testing.md`) is the same. It is the
  second cause and not the first. The tick's step is `pow_2`'s, 34 and
  38 gas: a side that holds no code pays the jump over the other (a
  side of a branch that holds no code, above). The tick has no two
  choices of one test, nor has `expWad`; `LogExpMath.pow` has, within
  what the walk can count, and is laid out so already.

### Candidates

None was built when this was written; A and C are since (below). "Scratch" is measured on a code a changed copy of the
optimizer gave, in revm, the checker not having seen it; the patches
are `.context/exp64/out/one-branch-forced.patch` (the comparison left
out, as a stand-in for A) and `rename-in-place.patch` (C), against
`cde9b68`.

| | What changes | Lines, estimated, and counted from | `pow` here | Tick, `LogExpMath.pow`, `expWad` | Paths that get dearer | Artifacts under `examples/` and `tests/` that change |
|---|---|---|---|---|---|---|
| A | `no_way_dearer` compares without walking where it can: a test whose sides hold no other test is counted alone, the worse of its two ways added, so 121 such tests are 242 comparisons | 60 to 90 of `structured.rs`, from `ways` (44 lines) and `no_way_dearer` (19); a kernel under `tests/` that the walk cannot count | scratch: 6,682 B for 7,422, the mean 6,111 for 7,807 (solc 7,454), every call below | none, by count and not by a build: no walk runs out in the three (the tick and `expWad` have no two choices of one test; `pow` of the logarithms has its one branch already) | none seen: each kind of step is cheaper both ways, 57 and 65 for 91 and 83. No proof of it but the comparison A would make | none, by count and not by a build: no walk runs out there (52 comparisons, each finished), and a comparison that answers as the walk does where the walk ends changes no code |
| B | A side that holds no code: ISZERO before the JUMPI, which goes to the join, the side that computes falling through ("a side of a branch that holds no code", above) | 80 to 130 of the optimizer, 55 to 70 of `Refine.lean`, up to 10 of `Gen.lean`: that section's estimate, from the two `ite` cases of `rule_sound` | estimated: 8 less a clear bit of `pow_2` and 2 more a set one, about 210 less on the call above | measured there on 2026-12-07: the tick's mean 900 to 834 and tick 0 861 to 701. The other two: not measured | measured: the tick's costliest 934 to 964. Estimated: 2 a set bit here, up to 114 on a call with every bit of `pow_2` set | measured on 2026-12-07: none, 296 files of 296 |
| C | A value read for the last time takes its choice's name where it lies, and is not brought to the top for it | 11 in scratch, in `run_with`; what `Gen` must then follow was not looked at | scratch: 7,299 B, the mean 7,435 (0.997 of solc's). With A: 6,479 B, the mean 5,735 (0.769) | scratch: `LogExpMath.pow` 2,052 to 1,979 B, its means 1,756 to 1,718, 2,378 to 2,273 and 2,404 to 2,301; the tick and `expWad` the same bytes | none seen on the calls below; the paths of the eight codes were not compared one by one | scratch: 8 of 64, each smaller and cheaper on the model's costlier path: `babyjubjub` 4 (`contract` 685 to 681 B, `key` 308 B and 747 gas to 305 and 739, `key-early` 329 and 769 to 327 and 763, `key-require` 322 and 768 to 320 and 762), `imt`'s `verify` 13,613 and 12,403 to 13,606 and 12,381, `poseidon2`'s `sponge` 6,544 and 26,502 to 6,533 and 26,432, `tests/control`'s `blend-twice` 116 and 212 to 113 and 196 and `pick-apart` 114 and 283 to 108 and 273 |
| D | Nothing in the optimizer: `--fall-cheap 1` in the function's Makefile, the side that computes set apart as solc does | 0 | measured: the mean 7,714 for 7,807, still above solc's; with A (scratch) 6,067 | measured on 2026-12-07: the tick's mean 888 and tick 0 630 | measured: the costliest call here 7,700 to 9,427, with A 6,436 to 7,613; the tick's 934 to 1,121 | none: a flag of one kernel |

Each call named in `testing.md`, and the mean of 5,000 triples of 128
bits. A figure in brackets loses to solc's:

| Call | solc | As built | D | A | A and D | C | A and C |
|---|---:|---:|---:|---:|---:|---:|---:|
| `x` = 2^128 - 1, `y` = `z` = 1 | 9,492 | 7,700 | 9,427 | 6,436 | 7,613 | 7,658 | 6,064 |
| `x` = 1, `y` = 2^128 - 1, `z` = 1 | 4,022 | [5,947] | [4,847] | 3,923 | 3,373 | [5,269] | 3,515 |
| `x` = 1, `y` = `z` = 1 | 5,597 | [7,905] | [6,200] | [5,881] | 4,726 | [7,227] | 5,473 |
| `x` = 2, `y` = `z` = 1 | 5,564 | [7,910] | [6,161] | [5,865] | 4,688 | [7,226] | 5,463 |
| `x` = 0x123456789abcdef, `y` = 3, `z` = 7 | 7,477 | [7,764] | [7,797] | 6,173 | 6,140 | 7,440 | 5,783 |
| the mean of 5,000 | 7,454 | [7,807] | [7,714] | 6,111 | 6,067 | 7,435 | 5,735 |
| the 82 edges, 24 of them reverts, the mean | 3,979 | [4,421] | [4,169] | 3,314 | 3,233 | [4,107] | 3,076 |
| Size | 5,485 B | 7,422 B | 7,422 B | 6,682 B | 6,682 B | 7,299 B | 6,479 B |

- A is the one this function turns on: it alone takes the mean below
  solc's, and it changes no code that is kept. With it two of the five
  calls still lose, by 5%, where few steps have something to do; C
  with it leaves none of them losing.
- B's case was "if a second function with such sides comes": this is
  one, for `pow_2`, and what B gives it is an estimate.
- By the rule for a change for gas, C has artifacts under `examples/`
  that gain by the model, and nothing here says no path of theirs gets
  dearer: that is what would be measured first.
- Not a matter of gas, seen on the way: the function's shared copy is
  not laid out at all, 65 values on the stack at its first operation,
  constants read in more than one region being loaded before
  everything. The copy as written is the one built.

### A, built: two layouts compared a test at a time (2026-12-08)

Built as a defect put right and not as a layout: the code with one
branch for a test was made already and dropped, because the comparison
gave up. B and D are not put in: each makes a measured path dearer
(the tick's costliest 934 to 964; this function's 7,700 to 9,427).

- What changed, in `no_way_dearer` of `structured.rs` and nowhere
  else. A test is counted apart where every branch on it, in both
  layouts, holds no step inside either side: no branch, no
  requirement, no jump by a table (`bare`). The walk does not take
  such a test both ways. It notes each branch on one that it passes,
  with what a call saves there either way, and where a way through
  the new layout meets one through the old, the least of what the new
  saves on those tests less what the old does is added to the
  comparison: for each test the lesser of its two ways, summed
  (`slack`). A requirement is compared with the branches noted before
  it. 109 lines added and 36 taken out, and a test of 55.
- Why it cannot answer yes where the walk would answer no. The walk
  compares the two layouts on every call, a call being how each test
  goes; it takes a test it has not met both ways, so any combination
  is a call to it. A layout's price of a call is its costlier path
  less what each branch the call meets saves by the side it takes.
  - How a test counted apart goes decides nothing else. Nothing lies
    inside its branches, so no other branch and no requirement is met
    or missed by it; and its own branches lie inside branches on
    other tests only, since a branch with one inside it is not bare.
    Which of its branches a call meets, and which requirements with
    which of them before, is settled by the other tests alone.
  - So with the other tests fixed, one way through each layout, the
    old price less the new is a number plus one term for each test
    counted apart, a term that depends on that test alone: what the
    new layout's branches on it save less what the old's save, as it
    goes. The tests go as they will, each without the others, so the
    least of the sum is the sum of each term's least.
  - That least is what the walk finds by going both ways at each of
    those tests, computed and not bounded: the answer is the walk's
    wherever the walk ends. A test with a step inside a branch is
    walked as before, and where that walk runs out, or meets a jump
    by a table, the answer is no as before.
- Held to the walk by a unit test: 4,000 pairs of small traces from a
  fixed sequence, branches to two deep and requirements, each pair
  compared with its bare tests apart and with every test walked, to
  the same answer; more than a hundred pairs of each answer have a
  test apart. Two wrong versions fail it: the greater of a test's two
  ways for the lesser, and a requirement compared with no branch
  before it.
- The artifacts: every file the `regen` targets write comes out as
  the bytes kept, 322 files of the 65 codes there were (`cmp` of
  each), built one at a time, the largest process 1.54 GB (the
  SPHINCS verifier), 1,088 s in all.
- A kernel that the walk cannot count, `bitPairs` of `tests/control`:
  18 bits of a word, each a test that chooses two values. 18 is the
  least: the walk's 2^20 steps are steps and not ways, and with 17
  tests it ends, both binaries giving the same 460 B.

  | | Solidity | The binary before | This one |
  |---|---:|---:|---:|
  | Size | 118 B | 640 B | 488 B |
  | Branches | | 36 | 18 |
  | The model's costlier path | | 1,261 | 918 |
  | 5,000 words, the mean | 1,881 | 1,203 | 830 |
  | no bit set | 1,459 | 1,261 | 748 |
  | the first bit alone | 1,506 | 1,247 | 744 |
  | every bit set | 2,305 | 1,145 | 914 |
  | every bit but the first | 2,258 | 1,159 | 918 |

  Its theorem, three tampered copies refused (two facts, and a join
  that says the two choices lie in each other's slot) and the cost
  check with a call on the costlier path are in `make rules`.
- The first user's `pow` with it, the source written around the
  branch as above, beside the scratch build that left the comparison
  out: the same bytes. So no group fell out of the comparison. The
  theorem builds (43 s, the largest process 2.28 GB), two tampered
  codes are refused, the six comparisons agree and each call is at
  its model's price; `evmrun cost` passes with `path:any`.

  | Call | solc | Before | Scratch | Built |
  |---|---:|---:|---:|---:|
  | `x` = 2^128 - 1, `y` = `z` = 1 | 9,492 | 7,700 | 6,436 | 6,436 |
  | `x` = 1, `y` = 2^128 - 1, `z` = 1 | 4,022 | [5,947] | 3,923 | 3,923 |
  | `x` = 1, `y` = `z` = 1 | 5,597 | [7,905] | [5,881] | [5,881] |
  | `x` = 2, `y` = `z` = 1 | 5,564 | [7,910] | [5,865] | [5,865] |
  | `x` = 0x123456789abcdef, `y` = 3, `z` = 7 | 7,477 | [7,764] | 6,173 | 6,173 |
  | the mean of 5,000 | 7,454 | [7,807] | 6,111 | 6,111 |
  | the 82 edges, 24 of them reverts, the mean | 3,979 | [4,421] | 3,314 | 3,314 |
  | `x` zero: returns zero | 463 | 268 | | 235 |
  | `x` and `y` zero: reverts | 416 | 222 | | 211 |
  | `z` zero: reverts | 333 | 172 | | 172 |
  | Size, and the model's costlier path | 5,485 B | 7,422 B, 8,169 | 6,682 B, 6,553 | 6,682 B, 6,553 |

  Two calls still lose to solc, by 5%: those where few steps have
  something to do, the second cause above.
- What `adder lean` takes, the binary before and this one in turn,
  twice, one process at a time (seconds, and the most memory the
  process held):

  | | Before | After | Before | After |
  |---|---|---|---|---|
  | this `pow` | 2 s, 688 MB | 2 s, 628 MB | 3 s, 686 MB | 2 s, 629 MB |
  | `examples/poseidon`, T3 | 174 s, 1,306 MB | 172 s, 1,361 MB | 169 s, 1,357 MB | 175 s, 1,223 MB |
  | `examples/imt`, `verify` | 167 s, 1,156 MB | 164 s, 1,354 MB | 166 s, 1,108 MB | 158 s, 965 MB |

  The two of `examples/` are its longest builds, and their codes are
  the same from both. Memory is sampled twice a second and varies by
  more than the binaries differ.
- Noted and not changed: this function's shared copy is not laid out
  at all (65 values on the stack at its first operation). The copy as
  written is the one built, before and after.

### C, built: a value named where it lies (2026-12-08)

Measured first, and built because both conditions held: no call of a
code it changes costs more, and `Check.lean`, `Sound.lean` and
`Refine.lean` are as they were. `Gen.lean` is too.

- What changed, 12 lines of `run_with` in `codegen.rs`. The end of a
  branch's side is an operation that is no instruction, a new name for
  its one operand (`arm_end`), and the operand was brought to the top
  to take it. Where the operand is read there for the last time and
  lies once on the stack, it now may take the name where it lies, at
  no cost; the arrangement that brings it up is still tried, and the
  cheaper is kept.
- The checker follows the code as it is. For each of the nine codes
  that change, `Gen` wrote the proof file from the code a scratch
  build gave and Lean checked it before anything was put in (the
  longest `examples/imt`'s `verify`, 41 s and 2.79 GB; the sponge 25 s
  and 2.11 GB).
- Nine codes change, the others are the bytes kept (327 files of 66
  codes after the four `regen`s, `cmp` of each, one build at a time,
  the largest process 1.50 GB, 1,070 s). Each beside the code it
  replaces on the inputs its Makefile's `diff` runs, the files of
  points and of paths among them, call by call (`evmrun diff <kept>
  <new> ... each`, which is new with this):

  | Code | Size | The model's costlier path | Calls | Dearer | Cheaper, and by at most |
  |---|---|---|---:|---:|---|
  | `babyjubjub` `key` | 308 to 305 B | 747 to 739 | 6,000 | 0 | 6,000, 8 |
  | `key-early` | 329 to 327 B | 769 to 763 | 6,000 | 0 | 6,000, 6 |
  | `key-require` | 322 to 320 B | 768 to 762 | 6,000 | 0 | 6,000, 6 |
  | `contract`, each of its functions and another selector | 685 to 681 B | | 13,000 | 0 | 12,000, 6 |
  | `imt` `verify` | 13,613 to 13,606 B | 12,403 to 12,381 | 5,000 | 0 | 2,985, 704 |
  | `poseidon2` `sponge` | 6,544 to 6,533 B | 26,502 to 26,432 | 5,500 | 0 | 2,514, 70 |
  | `tests/control` `blend-twice` | 116 to 113 B | 212 to 196 | 10,000 | 0 | 10,000, 16 |
  | `pick-apart` | 114 to 108 B | 283 to 273 | 10,000 | 0 | 10,000, 10 |
  | `bit-pairs` | 488 to 421 B | 918 to 816 | 10,000 | 0 | 10,000, 102 |

  A call that is not cheaper costs the same: a revert before the
  branch, or another selector. One code has a loop, `verify`: a turn
  is 12,161 and then 12,139. The two calls of `imt` and of the sponge
  through a Solidity contract were not run old beside new; they are
  the same codes behind a caller.
- Functions held out, the binary before and this one:

  | | Size | The model | Calls | Dearer | Cheaper, and by at most | The means |
  |---|---|---|---:|---:|---|---|
  | `LogExpMath.pow` | 2,052 to 1,979 B | 2,571 to 2,476 | 35,506 in eight kinds | 0 | 22,898, 126 | the series near 1 1,756 to 1,718, above 2,378 to 2,273, below 2,404 to 2,301 |
  | the first user's `pow`, written around the branch | 6,682 to 6,479 B | 6,553 to 6,145 | 20,082 in five kinds | 0 | 9,667, 408 | 5,000 triples 6,111 to 5,735 (solc 7,454), the edges 3,314 to 3,076 |
  | the same as first written | 6,697 to 6,505 B | 6,589 to 6,217 | 20,082 | 0 | 9,667, 372 | 6,144 to 5,772, the edges 3,337 to 3,115 |
  | the tick, `expWad` | the same bytes | | | | | |

  The checker has not seen these four codes of the functions held
  out: they are scratch builds.

## Against code assembled by hand, 2026-12-09: read and counted, nothing built

A leanSPHINCS verifier assembled by hand (zerodevapp/kernel-7579-plugins,
pull 67, commit `06aad95`, MIT; its generator read under
`.context/heldout/hand-sphincs/`, not run and not copied here) states
58,850 gas and 22,502 B. Its profile differs: a chain's hash takes 64
bytes and a tree's 80 where ours take 48 and 64, and a FORS tree has
ten levels (eleven hashes) where ours has nine and a leaf (ten).

**By unit.** Theirs is counted from the generator by the prices
(KECCAK256 30 and 6 a word); the sum comes to about 58,720. Ours and
the verifier's are measured: `make -C examples/sphincs gas` (the first
known answer) and `evmrun trace artifacts/verify.hex`.

| Unit | By hand, counted | Here, measured | The verifier, measured | |
|---|---|---|---|---|
| a chain's step | 63 | 63 | | the same |
| a chain's start: dispatch, the read, its end stored | 42 | 94 (from 10,075) | | **loses, 52** |
| a layer's 64 chains and 64 steps | 6,750 | 10,075 | 10,248 | **loses, 3,325** |
| the hash of the chains' ends | 240 (1,072 B) | 316 | 273 | **loses, 76**, to the verifier too |
| a tree's level without its hash | 74.5 | 106 (FORS), 130 (a layer) | | **loses, 31 and 55** |
| a tree's level | 122.5 (80 B) | 148, 172 (64 B) | 164 | **loses**; a layer's to the verifier too |
| a FORS tree | 1,352 (11 hashes) | 1,630 (10) | 1,531 | **loses, 278**, to the verifier too |
| the FORS trees | about 32,440 | 39,824 | 37,382 | **loses** |
| the three layers | about 25,364 | 36,679 | 36,554 | **loses** |
| the call | 58,850 (as stated) | 77,006 | 74,458 | **loses, 18,156** |
| the code | 22,502 B | 3,850 B | | smaller |
| the call with the code's bytes at 200 gas over 500 calls | 67,850 | 78,546 | | **loses, 10,696** |

Estimated: at our profile theirs would be about 54,100, the difference
about 22,900: the chains' starts 9,984 (52 times 192), the FORS levels
11,750, the layers' levels 1,440, the ends' hashes 228.

What a chain's 94 is (the trace): a calldata word at a computed
offset, the jump by a table (PUSH32, BYTE, ADD, JUMP), the address
word stored, a call for every four chains, and the ends returned on
the stack and then stored. What a level's difference is: the address
fields put together at each level (24 and a store of 5), the sibling
copied from calldata at each level, and the two words placed by SHL,
ADD and XOR (about 29) where the hand code has a JUMPI and a SWAP1.
The last is the jump of `control-flow.md`, not one of the three below.

**Three transformations, in general.** None is of this scheme. Lines
are estimates, raw and then at stage 1c's ratio of 1.8.

a. *A loop whose count is under a small constant, entered in the
   middle of its copies.* A loop of count `n` with a fact `n ≤ N`: `N`
   copies of the body one after another, each behind a JUMPDEST, and a
   computed JUMP to the copy `N - n`; no counter. Chosen by the cost
   model beside the loop: a turn's counter and test (22 to 30 gas) and
   the entry and exit against one dispatch (20 to 35) and the copies'
   bytes at 200 a byte over `--runs`; kept if no count is dearer. What
   there is: the code's side is `ways_to` and `seg_to` (a way's
   segment runs one copy into the next way's state), and
   `examples/sphincs` has that shape because its source writes a
   `choose` of four. Needed: `unrollOk` in `Refine.lean`, the source's
   loop of count `n ≤ N` is the kernel's choice of `N + 1` (mutants: a
   copy that skips the one before; `N` one too small); and, optional,
   `strideOk` in `Check.lean`, a destination computed as a base and a
   stride times the selector, no table (mutant: a stride a byte off;
   10 to 15 gas a dispatch). Users: the scheme's chains (`N` 3) and
   `imt`'s `iterate depth` (32). 1,000 to 1,600 lines, 1,800 to 2,900.
b. *A loop of a constant count written out, constants folded in each
   copy.* Also a function called several times with constant
   arguments. The turn's number and offsets become PUSHes. Chosen as
   `--form` chooses: each form built, the cheapest kept, bytes at 200
   over `--runs`, a form past 24,576 B (EIP-170) dropped. The hand
   code's chains are 12,288 B: 4,915 gas a call at 500 runs for about
   10,000. What there is: `unrolled` proves a form of `iterate` by a
   number the source names; a `for` is not unrolled; folding is
   `foldOk`. Needed: `inlineOk` in `Refine.lean`, a call's result is
   the node of a copy of the body (mutant: two arguments exchanged;
   users: `chainBlock`, `tests/do`'s `blend`, the held-out `_verify`'s
   hash), and `unrollOk` at a literal count (users: the layers' levels,
   `tests/hash`'s `climb`). Not measured: the time and memory of
   `pieceOk` and of a segment's `decide` on a code of 20 kB; probed
   when this is next. 800 to 1,400 lines, 1,450 to 2,500.
c. *Calldata copied once and read at constant addresses; the part of a
   hash's input that does not change written once.* A run of calldata
   read several times is one CALLDATACOPY and MLOADs; copied where a
   hash reads it, the copy at each level goes. Bytes of a hash's input
   that are the same node at every turn are stored before the loop and
   only the rest written in the turn. Chosen by counting: the reads
   times what a computed read costs over an MLOAD, and the copies
   saved, against one copy and the memory. What there is: tags by the
   byte in a straight line (`byteTag`, `bytesSub`, `hashOk`'s cuts;
   read so, not probed); a store before a counted loop, and none
   before a loop that stops. Needed: `dataOk` in `Check.lean`, a
   stretch of memory tagged as calldata and an MLOAD in it the
   calldata word (mutants: an MLOAD 32 off; a read after part was
   overwritten; users: the scheme's siblings and chains, the held-out
   verifier's `verifyTraceFromCalldata`), and `keptAt` for memory in
   `Loop.lean` across the head of a loop that stops and across a call
   (mutant: a body that overwrites a byte of the part; users: the
   draw, the scheme). 900 to 1,500 lines, 1,600 to 2,700; it is one
   stage with values kept in memory.

All three, estimated: 10,000 from the chains (a and b) and 5,000 to
6,000 from the levels (c), to 61,000 to 62,000; the rest is the JUMPI
in a level and constants pinned on the stack.

**The held-out STARK verifier's hot loops, estimated** from the
figures of `../archive/stark-verifier.md` (second fixture):

| | Now | By the three | What moves it |
|---|---|---|---|
| `_verifyInPlacePtr` | 382,067, 437 a turn | a and b do not apply (the counts are the proof's); c 10 to 20 a turn, 9,000 to 17,000, 2 to 5% | the jump in a turn: 437 to 338 by hand, about 86,000 |
| `evalLinePolySwar` | 322,672, 135 a coefficient | b, if 64 is the configuration's: about 25 a turn, 30,000, 9%; at about 160 a coefficient it **still loses** | two residues to a word, none of the three |
| `hash2` | 36,000, of which 24,668 stores, loads and their addresses | next to nothing: its reads are at constant addresses already | the stack: 919 stores to 73 with 16 places, 18,000 to 20,000 |

So the three are worth 40,000 to 50,000 there, and the jump and the
stack come first: the order in `../archive/stark-verifier.md`.

**The source.** No transformation here rewrites a source. But
`examples/sphincs` is already shaped for gas (`testing.md`, the open
defects): a and b go in only when the plain source costs no more.

**The plain source, built and measured (2026-12-09).** Held out
(`.context/heldout/sphincs-plain`): `chain` a function with a `for` of
its steps (`iterate n`), a FORS tree's nine levels a `for`, a layer's
eight levels a `for`, no `chainBlock`; from `accepts` on it is the
example's. The reader takes it and the optimizer builds it (222 s
with the export, peak 2,110 MB). `Gen` refuses it: "a loop in a
function that writes at an address is not followed yet". The
optimizer has `chain`'s result written where the hash of the chains'
ends reads it, and a loop in such a function is the case `Gen` does
not follow. So the plain code has no theorem; what `Gen` would say of
the rest is not known. In revm it agrees with the verifier's own code
on the example's 5,238 inputs (`make diff` there), each call at its
model's price.

The first known answer (`evmrun call`, and `evmrun stretches … KECCAK256
12 13 22 243 244 245 307 308 309 310 311`):

| | Plain | Shaped (the example) | The verifier's own | By hand (theirs, as published) |
|---|---|---|---|---|
| a call | 102,959 | 77,006 | 74,458 | 58,850 |
| size | 5,393 B | 3,850 B | 12,395 B | |
| the FORS trees and the bottom encoding | 44,040 | 39,824 | 37,382 | |
| a FORS tree, hashes 13 to 22 | 1,806 | 1,630 | 1,531 | |
| a layer (the bottom) | 19,181 | 11,870 | 11,914 | |
| its 64 steps of chains, hashes 244 to 307 | 17,451 | 10,075 | 10,347 | |
| one step in a chain (245) | 111 | 63 | 63 | |
| the hash of the chains' ends | 279 | 316 | 273 | |
| a level after the first | 169 | 170 to 172 | 164 | |

The cuts are by hash and take what lies between: the sum of an
encoding's digits is in the steps' row for the verifier's code and in
the first level's for the other two.

The plain source **loses** by 25,953, and the chains are 22,000 of it
(7,376 a layer, three layers): a step is 111 for 63, and each of the
64 chains pays about 160 beside its steps for 94 (a call, a loop's
entry and exit, a result written at an address). A FORS tree is 176
dearer, 4,200 over the 24. The levels of a layer are the same. So the
condition for a and b is not met, and what the shaped source buys is
the chains. Which of a and b would close it was not measured.

A signature that is refused loses in both, as before: the mean of the
4,800 changed ones is 108,743 plain and 80,310 shaped for the
verifier's 54,688. Why the verifier's is cheaper there was not looked at
in this stage.

## A value sent to memory while the stack is laid out: the design, 2026-12-09

The first of the bar's rows. `../archive/stark-verifier.md` ("A wide state") has
why `hash2` stores 919 values and what a layout written by a fixed
rule costs (19,898 for 36,000). `tools/lay.pl` was that probe; its
rule is written again here in `src/`, and the script is not called.

**Where.** In the scheduler itself (`codegen.rs`, `run_with`), not
before it. A state of the search is today a stack; it becomes a stack
and what is in memory: for each value kept there its place. Two moves
are new.

- *A load.* Where the search arranges an operation's operands
  (`arrangements`), an operand that is in memory may be pushed from
  there: PUSH of the place and MLOAD. The value stays in memory until
  its last read, and what `legal` asks of a value still to be read (a
  copy left on the stack) memory answers too.
- *A store.* Before an operation's operands are arranged, a state
  whose stack is longer than C sends values away until it is not.
  Which: of the slots a SWAP reaches that are not this operation's
  operands, first a copy nothing reads (SWAP and POP, as `cleared`
  does); else the value whose next read is furthest ahead, counted in
  operations of the stretch being scheduled, one read by nothing in
  the stretch being furthest of all. It is brought to the top and
  stored: SWAP, PUSH of a place, MSTORE. Not the count of reads: the
  value read most is the one a stack keeps cheapest.

**Places.** A place is free again when its value has been read for the
last time, and a store takes the lowest free place. So memory grows to
the most that are in use at once on the path kept, not to the number
of values stored. The places begin where the values of `--spill`
begin today: after the words returned and what a hash is taken from.

**How many on the stack.** C is not chosen from the kernel. A build is
made for C = 15 and downward, and the first that can be laid out is
kept; then the next below is built too, and so on while the cost
model's price falls. 15 is the most there is room for: an operation
of three operands with all three copied reaches 18 slots otherwise,
and DUP16 and SWAP16 are the last. Where an arrangement is still out
of reach for some C (a pinned constant under the values, copies left
dead) the build for that C fails as any build does, and the next C is
tried. A value past the reach of a SWAP cannot be stored; the bound
on the stack's length before every operation is what keeps one from
getting there.

**When.** Only where the kernel cannot be laid out on the stack
alone, where today the most read values go to memory by count: a
kernel with no loop, branch or function. A kernel the stack holds is
not built a second time with stores: a value kept in memory costs a
store and a load, 11 or 12 gas, where a copy costs 3, and the second
build would double the time of every artifact for a layout the model
would seldom take. This is a limit of the search and is recorded as
one. `--spill N`, the choice by count, stays as an option that is
asked for; the search that tried N from 1 to 16 alone is replaced.
With a loop, a branch or a function nothing changes in this stage: a
value in memory across a join or a call is the stage "values kept in
memory" (the checker's `Kept` and a callee's region say when such a
word is still there, and no artifact has passed through them for a
value the optimizer chose).

**The checker.** No rule is new. A store at a literal place and a load
from it are what `--spill` writes today, and a place written a second
time was followed in the probe (`Hash2Hand.lean`, checked by the
kernel). If `Gen` refuses a layout the search makes, the checker is
not changed: the stage stops there and says which.

**The cost model.** A store is its PUSH (3, or 2 at place 0), its
MSTORE (3) and the SWAP that brings the value up (3); a load its PUSH
and MLOAD (3). Both are counted in the state's cost as any move is,
so the beam compares a layout that stores with one that does not.
Memory is paid once, at the end, up to the highest byte touched
(`memory_gas`), as today: the highest place any state on the path
kept used, carried in the state. The growth is not charged to the
store that causes it; with places used again it is tens of words, a
few hundred gas, and the same for every state within a word or two.
`evmrun cost` holds each call to the model, as for every artifact.

**The search's time.** One build of `hash2` is one pass of the beam
over about 2,400 operations; each C tried is one more, three to five
in all. That is the bound this stage adds, and it is measured below
when built. The 281 s of `sumOdd` (172 B) is another cost: a loop
laid out four ways, its turn a code of its own in every candidate
copy of the kernel. Keeping a turn's layout between candidates is
**not in this stage**: nothing here touches a kernel with a loop, a
memo of a layout has to give the same bytes as no memo for every
artifact (one more full rerun to show it), and it belongs with the
rest of control flow in a turn, which lays turns out in more ways
still. Back to back, on a machine other work was loading (load
average 5 to 24), the binary of `948b1fb` and today's: `first-over`
12.4 s and 13.5 s (the least of three runs each; they ran from 12 to
28), `sum-until` 45.9 and 53.5 s against 64.2 and 66.9 s (two runs
each), the peak 1.2 to 1.4 GB with either. So `sum-until` is 18 s
slower than before the three steps, and `first-over` the same within
the runs' spread.

**Lines, estimated.** 250 to 450 in `codegen.rs` and `structured.rs`
(the state and its key, the two moves, the eviction, the places, the
builds by C, the memory's top), with no Lean.

**Not in this stage**, noted for the next: a leave inside a side that
joins; a REVERT in place; the done word off the stack; `loop_stops`
(removed if `loop_leaves` covers it, or given a user under `tests/`);
a turn that calls a function that fails; a loop in a function that
writes at an address; a, b and c of "Against code assembled by hand".

## A value sent to memory while the stack is laid out: built, 2026-12-09

As designed above, with three differences found in building.

- **A swap to any depth, for an operand.** With the stores alone
  `hash2` came to 28,237: the search for an operation's operands
  swaps no deeper than 6 (`max_swap`), so a value read for the last
  time from deeper was copied, and its dead copy swapped up and
  dropped later, 14 gas where 9 would do. With swaps to 16 it was
  20,111, and a build took 150 to 300 s. With a swap past 6 tried
  only where it brings up what the operation reads, 19,506 at 16 on
  the stack and 20 s. That is what is built, and only where values go
  to memory.
- **17 on the stack, not 15.** The bound is on the stack's length
  before an operation, dead copies and constants among it, not on the
  values alive as in the script. Tried from 17 downward while the
  price falls: `hash2` 19,217 at 17, 19,506 at 16, 20,097 at 15; at
  18 no arrangement is in reach.
- **The choice by count stays first, and stores as it goes are part of
  the retry.** For a kernel where a few values kept in memory from
  where they are made is enough, the count is cheaper: a first form
  of `wide` below (forty words read back in the opposite order) was
  1,196 by count and 1,382 with stores as it goes: read from the two
  codes, the second keeps its stack within 17 and drops copies that
  the first leaves lying until the code returns. And the first
  commit of this (`a4319b9`), which tried the stores wherever the
  order as written failed, made `lateSum` of `tests/control` dearer,
  368 to 428: that kernel fails as written and is then laid out with
  each operation where it is first needed (`needed_order`), on the
  retry made when no copy of a kernel was laid out, and a layout with
  stores came before that retry. So the stores are tried there, on
  the same retry, beside the order by need, and the cheaper of the
  two is kept; where the count makes a build nothing after it is
  tried, as before. `hash2` and `wide` cannot be built by count or by
  need at all. Not done: comparing the count with the stores where
  both build.

**`hash2`** (held out; `adder lean out/hash2.graph artifacts hash2`,
103 s, peak 2.3 GB (below); `evmrun diff` against the artifact
before on the 6,132 inputs of `hash2-canon.txt` and `hash2-edge.txt`,
all agree, each call at the model's price; `evmrun prof` for the
counts; `prof` on the pool's scenario, the same roots):

| | Before | By hand, 15 | The optimizer | The baseline |
|---|---|---|---|---|
| a call | 36,000 | 19,898 | **19,217** | 34,926 inside the pool |
| size | 17,524 B | 8,301 B | 7,191 B | |
| MSTORE, MLOAD | 919, 2,468 | 115, 157 | 35, 235 | |
| DUP, SWAP and POP, gas | 1,894 | 8,177 | 8,264 | |
| pushes, gas | 10,101 for the addresses alone | 2,678 | 1,961 | |
| one hash asked by a contract (`Hash2Asks`) | 39,010 | 22,908 | **22,227** | 40,420 |
| `deposit()`, the first | 930,355 | 608,315 | **594,695** | 926,137 |
| `deposit()`, the second | 893,209 | 571,169 | **557,549** | 888,997 |

The optimizer is 681 under the layout by hand: it keeps 17 where the
script kept 15, stores a third as often and loads half as often
again, and pushes less. `Gen` accepts the artifact as it is and the
kernel checks its file (`Hash2Artifact.lean`, 2,588 lines for 2,915;
`Gen` and the build 139 s, peak 3,389 MB; the file alone 47 s, peak
3.4 GB). No rule of the checker is new, and `Check.lean` and the
trusted files are as they were.

**The optimizer's time and memory on `hash2`**, back to back, the
binary of `948b1fb` and today's (`/usr/bin/time -l`):

| | Time | Peak |
|---|---|---|
| before, as given: no copy laid out | 42.7 s | 2.28 GB |
| before, `--spill 1000`: 36,000 | 26.1 s | 1.71 GB |
| now, as given: 19,217 | 102.9 s | 2.33 GB |

Now is the first pass that fails, as before (43 s: the order as
written and the count from 1 to 16), and then the retry: the order
by need, and the stores at 17 and at 16 on the stack for each of the
two copies of the kernel (about 12 s a build). With the stores tried
first it was 43 s and 297 MB, and `lateSum` was dearer.

**Every other artifact.** `adder lean` again on every graph of
`examples/` and `tests/` with each Makefile's options, at `a4319b9`
(1,597 s, peak 2,201 MB): one artifact differed, `lateSum`, dearer
as said above, and nothing else. After the change that followed, on
the graphs of `tests/control`, `tests/straight` and `tests/hash`
again (186 s, peak 2,070 MB): none differs. The graphs of
`examples/` and `tests/do` were not built again after that change:
what it touched is the retry made where no copy of a kernel was laid
out, which among the artifacts `lateSum` alone takes; `make check`
reads the artifacts as they are and does not build them.

**A test that takes the path.** `wide` of `tests/straight`: twenty
words mixed three times, each round from the round before, up to
forty alive. The optimizer before this could not lay it out ("no
stack arrangement within reach"), by count or otherwise; now 778 B
and 2,074 gas, 29 stores and 62 loads. The Solidity beside it is
written here, with arrays in memory, and is no measure of the code:
no ratio is claimed. Its theorem is `wide_bytecode`; its
tamper cases are the code's and the facts' of any kernel, no case of
its own, there being no rule of its own.

**Lines.** 177 added and 57 removed in `src/` (`codegen.rs`,
`structured.rs`, one in `main.rs`) for an estimate of 250 to 450; 198
more are the test.

**Not built, and what it would take.**

- A kernel the stack holds is not tried with stores, and a kernel
  with a loop, a branch or a function has none: as designed.
- A calldata word read again is kept on the stack as any value, or
  stored and loaded; loading it again from calldata costs the same
  as from memory and needs no store. Not done.
- A constant that is stored is loaded for 6 where pushing it again
  is 3: the scheduler takes a constant on the stack for a value like
  any other.
- The growth of memory is paid at the end and not by the store that
  causes it, as designed: two states that differ by a place are
  ranked as equal.

## The plain `sphincs` to the hand code: the whole way, designed 2026-12-09

The second of the bar's rows: the source of
`.context/heldout/sphincs-plain` as it is, with its theorem, at 58,850
or less. Nothing of this section is built. The first known answer
throughout; "measured" is of that call, by the cuts of "The plain
source, built and measured".

**From 102,959 to 58,850, by transformation.** Each row is what one
transformation takes off, the rule it needs, the lines (raw, and at
stage 1c's ratio of 1.8), and what is not known. The first three
bring the plain source to what the shaped source is today, and their
sum is measured as a whole (the two sources, built): the split
between them is counted from the units.

| | Takes off | From | Rule | Lines | Not known |
|---|---|---|---|---|---|
| 0. a loop in a function that writes at an address, followed by `Gen` | 0: the theorem | | none expected: `loop_to` with the callee's region | 200 to 400, 350 to 700 | whether the loop's rule carries what the region says of memory as it is, or `Loop.lean` needs a lemma for it |
| 1. `chain`'s loop, a count of at most 3, entered in the middle of its copies (a) | 9,216: a step 111 to 63, 192 steps | measured, as part of 22,128 | `unrollOk` in `Refine.lean`; that the count is at most 3 has to be a fact the checker derives from the source's own arithmetic | 1,000 to 1,600, 1,800 to 2,900 | how the bound is stated to the upper check; `strideOk` left out |
| 2. `chain` laid out where it is called (b, `inlineOk`) | 12,900: beside its steps a chain 162 to 94, 192 chains | measured, as part of 22,128 | `inlineOk` in `Refine.lean` | half of b: 400 to 700, 700 to 1,250 | whether a call in a loop's turn is inlined by the same rule |
| 3. a FORS tree's nine levels written out (b, `unrollOk` at a literal count) | 4,216: a tree 1,806 to 1,630, 24 trees | measured | `unrollOk` at a literal count | the other half of b: 400 to 700, 700 to 1,250 | none: `unrolled` proves this form today where the source names it |
| *the shaped source's figure* | *25,953* | *measured: 77,006* | | | |
| 4. the 64 chains of a layer each with its constants (b, folded) | 9,984: a chain's start 94 to 42 | counted from the hand code's generator | `foldOk`, there | in 2 and 3 | the code grows by about 12 kB: the check's time (below); 42 is the hand code's, with a dispatch of its own |
| 5. calldata copied once, a hash's fixed part written once (c) | 5,000 to 6,000 | estimated from the trace of a level | `dataOk` in `Check.lean`, `keptAt` for memory in `Loop.lean` | 900 to 1,500, 1,600 to 2,700 | the two rules need two users each; the estimate is the widest here |
| 6. the two words of a level's hash placed by a jump | 3,800: about 16 of the 29, 240 levels | estimated: the hand code's JUMPI and SWAP1 | none if a join's memory may differ by side; else one in `Check.lean` | 300 to 600, 550 to 1,100 | what the checker says of memory where two sides stored the same two places in the other order |
| 7. the hash of a layer's ends | 228: 316 to 240, three | counted | none | with 4 | |
| *all* | *44,900 to 45,900* | | | *3,200 to 5,500 raw, 5,700 to 9,900* | |

(Rows 1 to 3 of this table do not stand as written: what each was
read from, and the rows again with what is measured, are in "Row 1
measured by hand, and the table's rows put right" below.)

So 102,959 comes to 57,000 to 58,100 against 58,850: **within reach
by the estimates, with 850 to 1,850 to spare**, which is less than the
error of rows 4 to 6 (their 19,000 is counted or estimated, not
measured). Said plainly: rows 0 to 3 reach 77,000 and that is
measured; whether rows 4 to 6 reach the bar is not known until each
is built, and the order below measures the widest estimate first.

**What remains, and why.** At our profile the hand code would be about
54,100 (its hashes are a word longer and its FORS tree a level
taller): 2,900 to 4,000 would remain against that. What it is, as far
as the trace says: constants the hand code keeps pinned in fixed
slots through a tree where the optimizer pushes them; the entry and
the checks of the call's shape, which the hand code does not make;
the address fields of a level put together from parts at each level.
None is a transformation of the eight; pinning is the stack's layout
across a loop, the stage after this one.

**The order.** 0 first (no theorem without it, and nothing else can
be checked on the plain source). Then 2 and 3 with 4, one stage: the
call written in place and the constants folded are one mechanism,
and the measure is the plain source at 77,006 and then at about
67,000. Then 1. Then 5 with values kept in memory, and 6 with the
rest of control flow in a turn.

**The check of a code of 20 kB, probed.** Row 4 makes the code about
12 kB longer, and b was written with this not measured. Two files
that exist were checked alone, `lake env lean -Dprofiler=true` on
each under `/usr/bin/time -l`:

| | Code | The file | Time | Peak |
|---|---|---|---|---|
| `examples/starknet`'s `column` (a contract of functions, its code mostly wide constants) | 19,122 B | 1,914 lines, 46 `decide +kernel` | 37.9 s | 2.49 GB |
| `hash2` as the optimizer now lays it out (a straight line, every byte an instruction or a short push) | 7,191 B | 2,588 lines | 46.7 s, one check 9.4 s | 3.36 GB |
| `hash2` before, recorded in `../archive/stark-verifier.md` | 17,524 B | 2,915 lines | 27 s | |

So a code of 20 kB is checked in under a minute and inside 4 GB, and
the time follows the instructions and the stores followed, not the
bytes: no wall for row 4. Not probed: 64 copies of a chain as 64
segments with a hash each and a dispatch, which no file has yet; the
nearest, `examples/sphincs` at 3,850 B with its four jumps by a
table, builds in `make check` with the rest.

## Rows 0, 2 and 3 of the plain `sphincs`, as they are built: designed 2026-12-09

The aim of the stage: `.context/heldout/sphincs-plain` has its theorem
as its source stands, and comes from 102,959 to 85,900 or less (the
12,900 of row 2 and the 4,216 of row 3, both measured). Written before
anything is built. Two things of the table above do not stand, and are
said first.

**Row 3 is not a transformation.** The reader already writes out an
`iterate` whose count is written in the source: it keeps a loop only
where the count is not known while it reads (`Read.lean`, where an
`iterate` is read). The plain source's graph says so
(`out/verify.graph`, counted by kind of node in each body): `forsTree`
is ten hashes and no loop, and `layer8` nine hashes, 64 calls and no
loop; the one loop of the kernel is `chain`'s. So there is no
`unrollOk` to write, and what the 4,216 is was read wrongly from the
two sources. Counted in the two graphs, a FORS tree of the plain
source has 30 `or` and 20 shifts by a word where the shaped source has
21 and 2, and one product, two differences and four `xor` fewer: 20
operations a tree, 2.2 a level (27 more and 7 fewer; 22 was written
here first, a sum made wrongly). They are the hand mask of the shaped
source (`w = u * 0x40004`, then `(w >> lam) & mask` for the two fields
of a level's address, where the scheme's text shifts and masks the
index twice) and a level's number written as a literal. Recovering it
is rewriting word arithmetic by what is known of a word's range (`u`
is below 1024 where `forsTree` is called, which the function's body
does not say): no general form of that is designed, and it is not
built here. The reader's writing out, for the record, is not chosen by
a cost model: a literal count is always written out.

So the stage's figure is 102,959 less row 2, about 90,000 if row 2
gives all of its estimate, and **85,900 is not expected to be reached**
by what is built here.

**Row 2 needs no rule of the checker.** The table names `inlineOk` in
`Refine.lean`. A function written out where it is called is the same
source read another way, and the reader already proves each reading
against the function as written: `f.placed` (every function written
out) and `f.by4` (a loop four turns at a time) are two, and the
optimizer already keeps the cheapest of the forms it is given
(`--form`, `<name>.form`). What is missing is a reading between
"every function called" and "every function written out".

### Row 0: a loop in a function that writes at an address

- **General form.** `Gen.follow` meets a loop (`Plan.turns`) while it
  follows a function given an address (`r.span`): the loop's parts,
  the steps to it, its entry, the branch at its head, its turn and the
  way back, are joined by the rules that carry a region (`seg_in`,
  `forkVal_in`, `loop_in`), with what the region says of memory kept
  through the loop. A loop that stops (`loop_stops`) and a call inside
  such a function stay refused unless the plain source needs them.
- **Rule.** None: `Gen` is not trusted, and the rules exist
  (`Frame.lean`, `Call.lean`). If the loop's rule turns out not to
  carry the region as it is, the lemma goes in `Loop.lean` beside it,
  and is said in the record.
- **Mutant.** No new rule, so no new refusal to show; the test
  kernel's artifact gets the tamper cases of any artifact (an
  instruction of the turn changed, a fact changed), which say `Gen`
  still writes a file the checker judges.
- **Users.** The plain `sphincs` (`chain`, and `layer8` once `chain`
  is written out in it), held out; and a kernel under `tests/` with a
  loop of hashes in a function whose result a hash takes.
- **Lines.** 200 to 400 of `Gen.lean`, as the table has it.

### Row 2: a function written out where it is called

- **General form.** `plain_kernel f placing`: for each function `g`
  marked `plain_fn` that `f` reaches, a kernel `f.placing.g` read from
  `f` with `g` written out at each call and every other function
  kept, with `f.placing.g.outcome` (or `denote`) stating `f`. The
  source of the function is not touched: the line may stand in
  another file of the package.
- **Rule.** None in `Check.lean` or `Refine.lean`. The proof that the
  kernel computes `f` is the reader's (`kernel_rfl` against the
  function, `outcome_plain`), which Lean's kernel checks like every
  other reading.
- **Mutant.** None new for the same reason: a wrong reading does not
  elaborate, and the artifact built from a form is checked against
  that form's kernel like any. The test kernel's artifact has the
  usual tamper cases.
- **Users.** The plain `sphincs` (`chain` in `layer8`) and a kernel of
  `tests/control` whose two functions cost differently placed and
  called.
- **Who chooses, and by what.** The optimizer: each form is laid out
  and the one kept has the least gas on the costlier path plus its
  bytes times 200 over the calls expected (`--runs`, 500 unless
  given): a byte of code is 200 gas once. A form whose code is past
  24,576 B (EIP-170) is no candidate. This is the measure of every
  other choice of the optimizer, and nothing new.
- **What it does not do.** The choice is per function, every call of
  it or none; the forms are those with one function written out (and
  `f.placed`, all): no pair is tried. A kernel written with `Build`
  has no reader and gets nothing. A function with a loop is not
  written out inside a loop's turn (a loop inside a loop is a loop in
  a function).
- **Lines.** 60 to 100 of `Read.lean`, 10 of `main.rs`, the test.

**Considered and not adopted: a certificate.** The optimizer writes
out calls on the source's graph before it lowers it, and hands over,
beside the kernel written out, where each node came from; a rule
`inlineOk` (`ownOk`, `copyOk`, `siteOk`, `bodyOk`, `kernelOk`) checks
that every copy is its function's body on the call's arguments, and a
theorem `inline_src` carries the outcome back to the source. Mutants
it would refuse: a copy that reads another argument, a copy whose loop
is on another body, a result taken from another node. It would choose
call by call, propose its own candidates, and serve a kernel written
with `Build`. Drafted to 660 lines of Lean, not compiled. Not adopted
because it is a rule, with its soundness, for what the reader proves
with none; it is the way if a choice per call is ever worth it.

### What the same two give the Circle STARK verifier, estimated

- **The evaluator's loops with a count in the source** (`for (i <
  16)`, `for (k < 14)`): read from a Lean function over
  `List.range 16`, they are written out today, always, and that is the
  evaluator's trouble and not its gain: 20,120 bindings, about
  175,000 B (`../archive/stark-verifier.md`). What it needs is the other way, a
  loop kept as a loop over a state in memory, and then a cost model
  that writes out only where the bytes pay: at 200 gas a byte over
  500 calls a turn of 300 B written 16 times instead of once is 1,800
  gas a call dearer, against about 40 a turn saved (the counter, the
  test, the jump back, the index arithmetic), 640: kept as a loop.
  Nothing of this stage changes that; row 3 as designed would not
  have either.
- **QM31 arithmetic called inside a loop's turn.** A call is about 30
  gas (`../archive/stark-verifier.md`) beside 170 to 220 for a product: written
  out, a product in a turn costs 14% to 18% less. In bytes a product
  is about 150 B a site: a turn with six products, 16 turns a call,
  saves 16 x 6 x 30 = 2,880 gas a call for 900 B, 360 gas a call:
  written out. A sum of two elements (about 45 gas) is written out
  wherever it is. This is `placing` on the product's function once
  the evaluator is a loop; the choice per function is enough while a
  function is either hot everywhere or nowhere.

### Row 0, corrected before it is built: memory put aside over a loop

Read in `Gen.lean` and `Frame.lean` before any of it was written: the
row needs a rule after all, and the table's doubt ("whether the loop's
rule carries what the region says of memory as it is") was the right
one.

- **What is missing.** A loop's states name the loop's own nodes, and
  of memory its head keeps the literal words and the words of its
  state (`headKeeping`); the state after the loop has those and no
  more. A value stored before a loop and read after it is forgotten.
  With `chain` called this does not show: a chain stores its end
  after its loop. With `chain` written out in `layer8` it is the
  whole form: the end of each chain is stored where the hash of all
  64 reads it, and 63 loops follow the first store. So row 2's form
  can be laid out and has no theorem without this.
- **General form.** A stretch of code proved for every set of
  machines that goes back a step keeping memory outside a region `R`
  writes in `R` alone. After it, what the state before remembered
  holds outside `R`, and nothing is known inside (`gone R`, the
  writes no longer known that a call leaves). `Gen` follows a loop as
  in a region of its own, the stretches its pieces write, a called
  function's among them.
- **Rule.** `asideOk R a b after`: `after` is `b` with, of memory,
  `gone R ++ a.mem`. Theorems `aside_in` (inside a function's region,
  which must hold `R`: `regionSub`) and `aside_to`. They rest on
  `BackIn.kept` and `memOk_gone`, which the rule for a call already
  uses. In a module of its own, `Adder/Aside.lean`, imported by the
  artifacts that use it: no other artifact is rebuilt for it
  (`testing.md`, the proposals of the same day).
- **Mutant.** The state after the loop that still remembers, where
  the loop may write, what was stored before it: `asideOk` is false
  of it, and where a word was stored inside the region the file shows
  the word found in that state and not in the honest one
  (`Gen tamper-aside`).
- **Users.** `tests/hash`'s `leaf4-walk` (four loops in a kernel's
  own code, an end stored before the next loop) and `leaf4-called`
  (the loop in a function that writes at an address, where the rule
  is used for every loop: the loop's rule is of a region at literal
  offsets, and the function's has stretches past an address); and the
  plain `sphincs`, held out. Two kernels of one test directory and
  one held out: no example under `examples/` takes it yet.
- **When `Gen` uses it.** In a function that writes at an address,
  for every loop. Elsewhere only on a second pass: the plan is
  followed as before, and where that fails, once more with memory put
  aside over each loop whose exit would forget a stored value. A file
  that was written without is written the same.
- **Not done by it.** A loop that stops, in a function that writes at
  an address, stays refused. A value a turn computes kept in memory
  for the next turn is the loop's state and not this.
- **Lines.** 50 of `Aside.lean`, 80 to 120 of `Gen.lean`.

## Rows 0 and 2 of the plain `sphincs`: built, 2026-12-09

What the two sections before designed, as it came out. The held-out
source has its theorem as it stands, and comes from 102,959 to
**100,428**, not to 85,900: row 3 was no transformation (said before
anything was built), and row 2 gave 2,531 of its 12,900.

**Built.**

- *Row 2, the reader.* `plain_kernel f placing`: for each function `g`
  marked `plain_fn` that `f` reaches, `f.placing.g` is the kernel read
  from `f` with `g` alone written out where it is called, and its
  theorem states `f`. One that cannot be read so is left out and said.
  The optimizer is given each as a form (`--form`) and keeps the
  cheapest by gas over the calls expected and 200 a byte; a form whose
  code is past what a contract may hold (EIP-170) is no candidate.
  `Read.lean` 69 lines, `main.rs` 9.
- *Row 2, the optimizer.* The form with `chain` written out was not
  laid out at first: the end of each loop lay on the stack until the
  hash of all 64, past any swap's reach. A hash of parts that takes the
  ends of two loops or more laid out in the same code is now given
  memory of its own, as a hash calls write into is, and each part is
  stored there as it is made, a loop's end at the loop's end
  (`apart_hashes`, and `stores_early` held back only by a call that may
  write there). Not chosen by the cost model: wherever the shape is
  found, in a kernel that does not branch. `codegen.rs` 71 lines,
  `structured.rs` 24.
- *Row 0.* `Adder/Aside.lean` (62 lines): `asideOk`, `aside_in`,
  `aside_to`, as designed. `Gen` (117 lines) follows a loop in a region
  of its own: always in a function that writes at an address, and
  elsewhere on a second pass, taken only where the first fails. No
  generated file that existed is written differently (the last check
  of this stage).

The estimates were 50 and 80 to 120 for row 0 (62 and 117), and 400
to 700 for row 2 (173 in all): row 2 as a form of the reader's needs
no certificate, which was most of its estimate.

**Two defects of `Gen` this met**, both fixed there, neither in a
checker:

- What a loop's head keeps of the writes before it (`keptBefore`) took
  a write that a later one had run over, and the head then promised a
  whole word where part of it was another's. The kernel refused each
  such entry (`entryKeeps`), as it must; `Gen` now keeps a write only
  while its bytes are read as it wrote them.
- A loop's check was named `exit{i}` by its state's number, and what a
  function leaves of memory `exit{f}` by the function's: in a kernel of
  65 functions the two met. A loop's is `exitOf{i}` where a function
  has that number.

**Users of the rule.** `tests/hash`'s `leaf4`: `leaf4-called` takes
`aside_in` (the loop of `walk`, a function that writes at an address)
and `leaf4-walk` takes `aside_to` four times (four loops in the
kernel's own code, the end of each stored before the next). The
mutant is `Leaf4CalledAsideTamper.lean`. Held out, the plain `sphincs`
takes `aside_in` 64 times. No example under `examples/` takes it.

**`leaf4`** (`make -C tests/hash regen`, `diff`, `cost`; the baseline
is a Solidity version written here, so no ratio is a result):

| Form | Code | Model, a turn of each loop | Mean of 5,000 calls |
|---|---|---|---|
| `walk` called | 181 B | 892 | 1,058 |
| `walk` written out, kept | 328 B | 774 | 928 |
| the same before a hash was given memory of its own | 332 B | 780 | 934 |

**The plain `sphincs`, by form** (`make regen` there: 1,486 s for the
five, peak 3,781 MB, group 3,829 MB; the optimizer's model, a turn of
each loop):

| Form | Code | Model | Cost over 500 calls | |
|---|---|---|---|---|
| every function called | 5,393 B | 102,968 | 52,562,600 | |
| `chain` written out | 10,801 B | 100,437 | 52,378,700 | **kept** |
| `forsTree` written out | | | | not laid out: a value 19 deep among 19 |
| `layer8` written out | 12,335 B | 106,721 | 55,827,500 | **loses**, 3,753 |
| `accepts` written out | 5,374 B | 102,926 | 52,537,800 | gains 42 |

One function at a time: no form has two written out. The form kept
agrees with the verifier's own code in revm on 5,038 of the example's
inputs (6, 8, 24, 200 and 4,800 of its five files), each call at its
model's price (`make diff` there), and
`SphincsPlain.verify_bytecode` states `verify` as written and depends
on `propext` and `Quot.sound` (the artifact file builds in 248 s,
peak 5,366 MB, group 5,414 MB).

**By unit**, the first known answer (`evmrun call`, and `evmrun
stretches … KECCAK256 12 13 22 243 244 245 307 308 309 310 311`; a
chain's start is a layer's 64 chains less 64 steps, over 64):

| | Plain, called | Plain, `chain` written out | Shaped | By hand |
|---|---|---|---|---|
| a chain's step | 111 | 117 | 63 | 63 |
| a chain's start | 162 | 127 | 94 | 42 |
| a FORS tree, hashes 12 to 22 | 1,806 | 1,873 | 1,630 | 1,352 |
| a layer (the bottom) | 19,181 | 17,802 | 11,870 | about 8,455 |
| a call | 102,959 | 100,428 | 77,006 | 58,850 |

**Why 2,531 and not 12,900.** The 12,900 was "a chain 162 to 94",
read off the shaped source. There a chain is no loop: it is entered
in the middle of its copies (row 1). With the loop kept, writing it
out takes off the call and the result written at an address, 35 a
chain, and the loop's entry and exit stay; the step is 6 dearer, the
loop's state now lying over more of a layer's stack. So rows 1 and 2
were not two gains to add: most of row 2's is row 1's.

**A loss inside the gain.** A FORS tree is 67 dearer in the form
kept, 1,600 over the 24. The copy of the kernel with shared nodes is
not laid out with `chain` written out ("function 65: operation 2: no
stack arrangement within reach: what it reads lies up to 10 deep
among the 11 values on the stack"), so the copy as written is kept,
and `forsTree` is dearer in it. Why an arrangement ten deep is out of
reach there was not looked at. With it the form would be about 98,800.

**Not done.** Row 1 and rows 4 to 6. A loop that stops in a function
that writes at an address. Two functions written out in one form. A
hash given memory of its own in a kernel that branches, or by the
cost model. The mask of a FORS level's address (the 20 operations a
tree of the section before).

**What the theorems do not say.** As `Statements.lean` of
`tests/hash` has it: nothing of Keccak-256 and nothing of gas.
`placing` is the reader's: no theorem says that two forms of one
function are the same code, only that each code computes the
function. The held-out theorem is of a package outside the
repository, and no `make check` builds it.

## The layout with stores where the old way succeeds: measured, 2026-12-09

The layout that sends a value to memory while the stack is laid out
is taken only where a straight kernel fails the old way. Forced here
by an option that is off by default (`--places P`, with `--reach R`
the depth of swap it may use; the old way is `--places 0`), to see
what it gives elsewhere. Nothing committed is changed by it: the
artifacts are rebuilt byte for byte without the options. Each figure
is the optimizer's model, held to revm by `evmrun cost`, and each code
is held to its baseline, or to the old way's code of the same graph,
by `evmrun diff`. Places and reach are written `P/R`.

**Kernels the old way lays out.**

| Kernel | Old way | 17/6 | 17/10 | 17/16 | 14/10 | 12/16 | 8/16 | |
|---|---|---|---|---|---|---|---|---|
| `poseidon2` `sponge` | 6,533 B, 26,432 | the same | the same | the same | | | | it branches: not applied |
| `mimc` `sponge` | 11,082 B, 16,964 | the same | | the same | the same | the same | the same | no value is sent |
| `starknet` `pedersen-x` | 19,077 B, 10,757 | the same | | the same | the same | the same | the same | no value is sent |
| `poseidon` T3, no hint | 10,722 B, 16,333 | the same | 10,720 B, 16,329 | 10,781 B, 16,513 | 11,102 B, 17,101 | 11,437 B, 17,790 | 12,033 B, 18,563 | gains 4 at 17/10, 6 at 17/12; **loses** 180 at 17/16 |
| `poseidon2` `permute` (the straight part) | 6,385 B, 13,138 | the same | 6,490 B, 13,419 | 6,509 B, 13,468 | 6,490 B, 13,419 | 6,674 B, 13,952 | 7,309 B, 15,223 | **loses** at every reach past 6 |

T3 also at 17/4 (the same), 17/8 (10,721 B, 16,330), 17/12 (10,719 B,
16,327), 16/6 (10,845 B, 16,702) and 15/6 (10,912 B, 16,718);
`permute` at 17/4, 16/6 and 15/6 (the same), 17/8 (6,463 B, 13,337)
and 17/12 (6,508 B, 13,465). The T3 of `examples/poseidon` is built
from a hint and flat (13,199 B, 11,658): the structured way does not
use the hint, and is 4,675 dearer with or without the stores.

**A piece of the Tornado evaluator** (held out,
`.context/heldout/stwo/formal/Stwo/SboxPiece.lean`): [TC-C1] of
`evalOods` over the first eight lanes, 16 constraints added by
Horner's rule, reading the verifier's own call
(`out/calls-tornado/call-1.hex`). What it returns in revm is what Lean
evaluates the function to on that call (`RunPiece.lean`).

| | Code | Gas of the call | A lane |
|---|---|---|---|
| the old way | not laid out (321 s): a value 20 deep among 26 | | |
| 17/16 | 8,738 B | 25,161 | 3,145 |
| 17/10 | 9,444 B | 26,909 | 3,364, **loses** 219 |
| 17/6 | 10,747 B | 30,301 | 3,788, **loses** 643 |
| the baseline's loop, 16 lanes (`tools/prof`, phases at lines 168 and 184 of `_evalOods`) | | 66,884 | 4,180 |

Ours is a call of its own, entry and return included, that reads the
array from calldata; the baseline's stretch is inside a call and reads
memory. The two are not the same unit, and the 0.75 is a guide to
whether a whole evaluator would win, no result. A layout takes 102 to
113 s.

**Read.** Where the old way succeeds the stores give nothing: no
value is sent in two kernels, and in the two where some are, the best
setting gains 6 in 16,333 and the default loses. So the layout stays
where it is, taken on failure. The depth of swap has no one best
value: 16 is best where the stack is deep (the piece, and `hash2`
before it) and 6 where the old way succeeds (T3 loses 1.1% at 16,
`permute` 2.5%). 17 places is the best count wherever a count was
tried. A choice of reach by the cost model, both laid out and the
cheaper kept, would cost a second layout: not built.

**What keeps it from a loop's turn and a function's body** (read in
`emit_laid`, not built; lines estimated):

- The condition `straight`: no loop, no branch, no function, no turn.
  What it stands for is that nothing says a value sent to memory is
  still there after a branch, a loop or a call.
- A turn: the places must be the same memory on every turn and
  outside what the turn's hash and tables write, and the turn's frame
  must say which are live at its head. 80 to 150 lines, and the
  checker's head already keeps literal words only, so `Gen` would put
  them aside as it now does a hash's parts (`Aside.lean`).
- A function's body: places in the function's own memory, counted in
  what it may write (`Function::writes`), so a caller forgets them.
  100 to 200 lines.
- Branches: a value sent on one side and read after the join. 150 to
  300 lines, and the search (`emit_sent`) is per region.

## Row 1 measured by hand, and the table's rows put right, 2026-12-09

Nothing built. The plain source's `chain` rewritten by hand in a copy
of the held-out package (`.context/heldout/sphincs-plain-row1`): the
loop of at most three steps as its three copies, entered at the step
the count leaves (a `choose` on the count, as `chainIn` of the shaped
source has it, with the plain source's own step). Everything else is
the plain source: `chain` still a function, called 64 times a layer.

**Measured** (`adder lean … --as called --form chain=…`, 354 s, peak
2,160 MB; `evmrun call`, `evmrun stretches`; the code agrees with the
verifier's own on the example's 5,038 inputs, each call at its model's
price). The first known answer; a chain's start is a layer's 64
chains less 64 steps, over 64.

| | Plain today (`chain` a loop, written out) | Plain, `chain` rewritten by hand, called | Shaped | By hand |
|---|---|---|---|---|
| a chain's step | 117 | 63 | 63 | 63 |
| a chain's start | 127 | 130 | 94 | 42 |
| a FORS tree, hashes 12 to 22 | 1,873 | 1,806 | 1,630 | 1,352 |
| a layer (the bottom) | 17,802 | 14,357 | 11,870 | about 8,455 |
| a call | 100,428 | **88,565** | 77,006 | 58,850 |
| the code | 10,801 B | 5,459 B | 3,850 B | 22,502 B |

The optimizer lays the rewritten `chain` out as a jump by a table of
its own accord ("a chain of tests of one node as a jump by a table,
284 to 246"). Its model's figure, 111,416, is the dearest way, every
chain at three steps, and is no call's.

**The same with `chain` written out is not laid out**: "function 1:
operation 2: … what it reads lies up to 17 deep among the 18 values
on the stack". The 64 ends lie on the stack until their hash, and a
hash is given memory of its own only for the ends of loops and only
in a kernel that does not branch; here there is no loop and every
chain branches. So rows 1 and 2 together were not measured: the
nearest is the shaped source, where four chains are a function.

**Does `Gen` follow it.** Yes, with the rules there are: `Gen` writes
the artifact file for the rewritten code and its own run of each
check passes (2 s; 2,688 lines; `seg_in` 93, `call_in` 91,
`choose_sound` 98, `forkVal_sound` 8, and the table by `ways_at` with
`waysOk`, once, in `chain`'s code). The file was not built: that
Lean's kernel takes each check is not shown. Nothing is missing for
the code; what is missing is the transformation, since the theorem
that file would give states the rewritten function, not the loop.

**Why the 12,900 and the 4,216 were wrong.** Both were read off the
difference of two sources, shaped less plain, split by unit, as if
each unit's difference were one transformation's.

- *12,900, row 2* was "a chain's start 162 to 94". The 94 is of a
  source where a chain is no loop and four chains are one function.
  Writing a loop out where it is called keeps the loop: 162 to 127,
  2,531 a call (built). And the rewritten chain, called, starts at
  130: the 36 between it and 94 are the block of four, which is
  neither row.
- *4,216, row 3* was "a tree 1,806 to 1,630" and named unrolling. The
  reader already unrolls. The 176 are the hand mask of a level's
  address, 20 operations a tree.
- *9,216, row 1* was "a step 111 to 63, 192 steps" and is low: the
  rewriting gives 14,394 from the plain source with everything called
  (102,959 to 88,565), since the loop's entry and exit go with it,
  and 11,863 from what is built today.

**The rows again.** Measured here or before, and still estimated:

| | From | To | Takes off | |
|---|---|---|---|---|
| 1. `chain`'s loop as copies entered in the middle | 100,428 | 88,565 | 11,863 | **measured**, by hand; needs the transformation and its proof (`unrollOk` with the bound) |
| 2. `chain` written out, with 1 | | | | **not measurable** today: not laid out |
| 2'. four chains a function (the shaped source's block) | 88,565 | about 81,650 | 6,912: a start 130 to 94, 192 chains | measured as a difference of two sources; no transformation designed |
| 3'. a FORS level's address by one mask | | about 77,430 | 4,224: 176 a tree | measured as a difference; no general form designed |
| *the shaped source* | | *77,006* | *423 not placed* | *measured* |
| 4. each chain with its constants | | | 9,984 | counted from the hand code's generator |
| 5. calldata copied once, a hash's fixed part written once | | | 5,000 to 6,000 | estimated |
| 6. the two words of a level's hash placed by a jump | | | 3,800 | estimated |
| 7. the hash of a layer's ends | | | 228 | counted |

So of the 41,578 between today and the hand code, 11,863 is measured
as one transformation, 11,136 is measured only as what the shaped
source has that the plain one has not, by two rewritings with no
general form, and 19,012 to 20,012 is counted or estimated. With all
of it the call would be 57,000 to 58,000; with rows 1 and 4 to 7 and
without 2' and 3', 68,550 to 69,550. **The bar is not reached by the
transformations that have a design.**

### Row 1 built, in the reader; the rows not built, 2026-12-09

Row 1 is built, and not as a rule of a checker (`unrollOk`): the
reader writes `chain` by cases of its count and proves once that it is
`chain` while the count is within its bound, which each of the 64
places it is called shows (`reader.md`, "A count with a bound"). The
held-out source is as it was; its code is the code rewritten by hand,
byte for byte (`cmp`), **88,565** on the first known answer with its
theorem (`make -C .context/heldout/sphincs-plain regen gas`), and it
agrees with the verifier on the 5,038 inputs (`make diff`).

| | Before (loop written out) | Now | By hand | Shaped | Hand code |
|---|---|---|---|---|---|
| a step of a chain | 117 | **63** | 63 | 63 | 63 |
| a chain's start | 127 | 130 | 130 | 94 | 42 |
| a FORS tree | 1,873 | 1,806 | 1,806 | 1,630 | 1,352 |
| the bottom layer | 17,802 | 14,357 | 14,357 | 11,870 | about 8,455 |
| a call | 100,428 | **88,565** | 88,565 | 77,006 | 58,850 |
| size | 10,801 B | 5,459 B | 5,459 B | 3,850 B | 22,502 B |

Decided the same day: the plain `sphincs` is built to row 1 and no
further. Rows 2', 3' and 4 to 7 stay in the table above as they are,
measured, counted or estimated, and are not built; what the designed
ones among them would reach is 68,550 to 69,550, an estimate, and the
bar of 58,850 is not reached by them.
