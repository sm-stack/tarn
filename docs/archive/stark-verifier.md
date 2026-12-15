# STARK verifiers

The targets are the three 128-bit verifiers below, with Fr255 Tornado
updated to proof v2 at `e58fb11` and the others at `b297a16`.
The project archived the M31 verifiers in `experimental/stwo-m31/`.
Their kernels remain regression cases. The historical profiles and
stage plans below describe that earlier target.

## The bar (2026-12-13)

The finalized leanSPHINCS row uses the warm Foundry meter. The two
Tornado rows use direct revm execution. The hash and Merkle results
are historical measurements.

| Target | Today | Limit |
|---|---:|---:|
| [leanSPHINCS at 164608f](../reports/lean-sphincs.md), `verify` on `key0_0` | 71,322 warm, 70,637 direct, 22,658 B (passed, full Runs proved) | ≤ 71,366 warm |
| `hash2` | 19,217 (passed) | ≤ 19,898 |
| Held-out Merkle layer, gas per turn | 333.2 (passed) | ≤ 338 |
| `Fr255TornadoVerifier.verify` (`p27_b12_q17`) | 926,389 gas, 21,172 B (passed, full Runs proved) | ≤ 1,076,939 |
| `Goldilocks3TornadoVerifier.verify` (`p28_b12_q17`) | 2,076,677 gas, 22,400 B (passed, full Runs proved) | ≤ 2,289,962 |
| `Fr255VmVerifier.verifyVm` (`p27_b12_q17`) | skipped | 1,576,362 or less |

The first three have source proofs. The older plain `sphincs` below
used a different scheme and bar. For `hash2`, see
`adder lean out/hash2.graph artifacts hash2` and the `evmrun diff`
on `hash2-canon.txt` and `hash2-edge.txt` in [layout.md](../design/layout.md).
For Merkle, see `make -C .context/heldout/stwo/merkle turn`, the
`layer` row on `mix.txt` in d-6b.

The last three limits are the approved targets. The Fr255 Tornado
limit is the Foundry external-call measurement in the v2 README
(`sed -n '17,25p' README.md` at `e58fb11`). Track B's
`make -C .context/heldout/stark128 gas` reports 1,057,449 execution
gas inside the direct revm frame for a 41,975 B proof. The EIP-7623
floor is 1,701,130 for withdraw and 1,702,310 for direct verify.
These measures have different scopes. The Tornado rows report direct
revm execution of production Rust bytecode for configured entries.
Both have full source-to-runtime `Runs` proofs, fit EIP-170 and
meet the gas limits. See [e-7f](#e-7f--loop-layouts-shared-countdowns-and-deep-operands)
for the exact configurations, fixture scope and proof commands.

## Ziren compression (f-2)

| Target | Runtime | Direct revm gas | Warm Foundry gas | Rust agreement |
|---|---:|---:|---:|---:|
| [Ziren at 7d69506](ziren-stark.md), fixed-shape `verify` | 11,460 B | 559,314,695 | 559,432,303 | 22/22 |

The single contract fits EIP-170. Its 1,230,628-byte call includes a
hash-checked arithmetic program. Execution requires raised gas limits
and exceeds Ethereum's transaction cap.

## Ziren CompactShrink (f-2c)

The [Keccak256Suite comparison](ziren-compact-verifier.md) used identical
ABI calls against OPSuccinct at `f7fcb145` and Adder on Osaka. Both fit
the 16,777,216 gas cap. Each cell gives transaction / execution gas.

| Entry | Raw | Zero runs |
|---|---:|---:|
| OPSuccinct | 13,775,279 / 10,580,055 | 13,646,830 / 10,790,610 |
| Adder | 13,573,843 / 10,378,619 | 13,453,303 / 10,597,083 |

Deployment fell from 144,547,882 to 23,574,708 gas (83.69%). All 874
decisions agreed. The 58 Adder modules cover the 35,058 KVE2 instructions
and WHIR computation. Each has a universal `Runs` theorem linking the
deployed runtime to Lean. The Solidity and Yul dispatchers, composition
and equivalence to Ziren remain outside these proofs.

<!-- Archived M31 rows at b297a16 under experimental/stwo-m31/
Poseidon2TornadoVerifier.verify 2,330,568
TinyVmPoseidon2TornadoVerifier.verify 3,224,526
TinyVmBlake2bTornadoVerifier.verify 5,270,963
-->

## Historical M31 plan at d4c84ee

The verifier the language grows toward since 2026-12-08: `stwo-solidity`
at `d4c84ee`, StarkWare's Stwo verifier in Solidity and Yul, to be moved
whole. This file is the plan: what the baseline costs, how one `verify`
is cut into kernels, functions and loops, what each wall needs of the
language and of the trusted files, what the scale needs of the reader
and the optimizer, and the order of the stages. Nothing here is built.
The record of the round that came before, with three of the verifiers
measured and `hash2` built, is `testing.md` ("A Circle STARK verifier,
held out").

The source stays under `.context/heldout/stwo/` until it is asked for.
The order is `WideFibVerifier` first (the channel, the PCS, FRI and
Merkle of the others, with constraints that fit a page), then
`Poseidon2TornadoVerifier` with its evaluator, then the two TinyVm
verifiers. A stage builds and proves first; gas comes after, and no
source is rewritten for it.

Measured and estimated are kept apart: a figure is measured where a
command is named, and an estimate says what it is counted from.

`WideFibVerifier` is not in the table: its gas is no goal. It is the
smallest verifier that goes through all of the common machinery, and
so the first to be built whole; its measure is that it is built and
proved.

The order: `hash2`'s layout; the plain `sphincs` to the hand code (a,
b and c of "Against code assembled by hand" in `layout.md`, and a loop
in a function that writes at an address); the rest of control flow in
a turn; arrays.

## What `WideFibVerifier` costs

Measured in revm (Osaka) with `tools/prof` of the held-out directory on
the project's four fixtures (`tools/scen-widefib.zsh`,
`log/verify-wf-*.prof`): execution gas of the call, without the
transaction's 21,000 and its calldata. The baseline is the project's
build (solc 0.8.36, via-IR, 500 runs, cancun), 19,534 B.

| Stretch of `verify()` | 2^8, q=31, b=5, l=4 | 2^8, q=19, b=8, l=6 | 2^14, q=31, b=5, l=4 | 2^14, q=22, b=7, l=6 |
|---|---|---|---|---|
| start: the header, the transcript, 17 sampled values | 17,218 | 17,218 | 22,354 | 22,354 |
| the constraint check | 20,980 | 20,980 | 20,980 | 20,980 |
| setup | 1,884 | 1,884 | 1,884 | 1,884 |
| commitments, the channel, the nonce, the queries | 193,554 | 110,573 | 201,184 | 130,295 |
| Merkle paths of the trace, three trees | 342,420 | 316,649 | 600,069 | 479,136 |
| quotients | 378,903 | 262,700 | 394,461 | 301,339 |
| FRI | 817,327 | 634,719 | 2,020,339 | 1,620,716 |
| all | 1,772,286 | 1,364,723 | 3,261,271 | 2,576,704 |
| forge, the same build | 1,779,991 | 1,371,116 | 3,285,013 | 2,593,759 |
| the project's README | | 1,339,528 | | 2,540,424 |

A stretch is cut at the line of a call in `verifySinglePointValues`
(552, 557, 572), not where a function's label first runs: solc moves
instructions of a later function ahead, and the first table of
`testing.md` had quotients and FRI wrong by that (corrected there).

By class, as in `testing.md`: what stops a function first. No class E:
this verifier's constraints are inside `verify`.

| Class | Functions | 2^8 q=31 | 2^8 q=19 | 2^14 q=31 | 2^14 q=22 |
|---|---|---|---|---|---|
| W: arithmetic that can be written as it stands | `M31`, `CM31`, `QM31` but the batch inverses; index and point formulas | 298,111 | 181,452 | 511,345 | 348,569 |
| T: a table read at a number | `indexToPointFast` | 110,841 | 65,620 | 235,902 | 166,698 |
| A: arrays as long as the proof says | `MerkleVerifier`, `CircleFriFold`, `CircleFriVerifier`, `_computeSinglePointFriAnswers`, `_sampleQueryPositions`, the batch inverses | 1,062,245 | 940,342 | 2,049,058 | 1,743,751 |
| C: the channel | `KeccakChannel` | 10,970 | 14,130 | 12,364 | 17,183 |
| G: `verify` and what solc writes outside a function | | 290,119 | 163,179 | 452,602 | 300,503 |

By wall, a function under every wall that stops it (they overlap):

| Wall | 2^8 q=31 | 2^8 q=19 | 2^14 q=31 | 2^14 q=22 |
|---|---|---|---|---|
| an array in memory as long as the proof says | 1,062,245 | 940,342 | 2,049,058 | 1,743,751 |
| a branch or a revert in a loop's body | 794,026 | 557,711 | 1,644,466 | 1,205,384 |
| a loop that ends on a condition | 728,399 | 514,680 | 1,696,883 | 1,242,152 |
| a table read at a number computed | 289,168 | 169,584 | 453,163 | 313,841 |
| the channel's two words in memory, and no other wall | 8,546 | 11,784 | 8,786 | 13,680 |
| a hash of a length the call gives | 436 | 745 | 438 | 750 |

The rows that carry it, second fixture (2^8, q=19): `_verifyInPlacePtr`
382,067; `evalLinePolySwar` 322,672; code outside a function 135,882;
`_computeSinglePointFriAnswers` 95,682; `indexToPointFast` 65,145;
`QM31.mul` 63,180; `QM31.foldPair` 39,843; `_rebuildEvals` 35,020;
`_sampleQueryPositions` 24,320. Two loops, the Merkle layer and the
last layer's polynomial, are 52% of the call.

These are a function's own lines; solc's checks of an index and of a
subtraction have no line and are counted as code outside a function.
`_sampleQueryPositions` called by itself is 64,474 at 19 queries and
142,163 at 31 (`control-flow.md`, "Step c, before it").

## The design looked at again, 2026-12-08

The first design, kept below as it was written, is the narrowest way
to get WideFib through: each structure is the shape that verifier
needs, and three of its shapes put the tool's convenience into the
source and into the trusted files (an index taken modulo a capacity,
an error's number in the state, a count on every loop that ends on a
condition). `memory.md`'s three shapes fell short this round for the
same reason: each was the shape of the functions then in view. This
section holds the design to another measure:

- the source is what a person would write: an `if` in a loop's body,
  a requirement or a revert in a loop, a loop that ends on a
  condition, Lean's `Array` with the meaning Lean gives it;
- how the code does it is the optimizer's: a mask or a jump, an error
  raised where it happens or after the loop, as long as the outcome
  is the source's;
- a trusted file gets a general meaning once and does not change as
  examples come, and takes no meaning chosen for the checker's ease;
- a limit that comes from one function's numbers is not in the
  language.

Nothing is built. Two cheap tests, which do not depend on the design,
were run; they are at the end of this section.

### Extension, or another representation

Asked of the kernel as it is (a graph of values, loops of a fixed
state) and of the rules (`seg`, `fork`, `choose`, `ways`, `loop`,
`call`), for (a) a loop with a condition to end on and with branches,
reverts and calls in its body, and (b) arrays read and written at
places computed, of a length set as the code runs. The grounds are
what each definition assumes, read in `Lang.lean`, `Check.lean`,
`Sound.lean`, `Loop.lean`, `Call.lean` and `Refine.lean`.

**(a) is an extension of the rules and a rewriting of what a loop and
a call mean.**

What stays as it is:

- The lower check and its soundness. `StateOk` (`Sound.lean:997`) is a
  pc, a tag for each slot and `MemOk`, for one environment and one
  list of nodes; `seg_sound`, `forkVal_sound`, `choose_sound` and
  `ways_sound` say nothing of loops. The 3,213 lines of `Sound.lean`
  are untouched.
- A branch in a loop's body that rejoins, and a call there. `loop_to`
  (`Loop.lean:298`) takes the body as any proof that carries the head
  after the test to the back edge, so `forkVal_to` and `choose_sound`
  fit inside it as they fit a function (`twoPicks`). What refuses a
  branch in a turn today is the reader (`Prog.simple`,
  `Expr.lean:771`: a body is `let_`, `call` and `ret` only) and the
  optimizer's layout, not a rule. Whether `Gen` can write the proof
  for a fork inside a turn was not established.

What assumes the present meaning, and is rewritten:

- **A loop is a total value.** `Loops.turned : Nat → Nat → List Nat →
  List Nat` (`Lang.lean:258`), `turn` and `turns` (326, 331), and
  `evalNode`'s line for `loop` give a list of numbers whatever
  happens. `Outcome` exists only above the kernel: `outcomeOf`
  (385) walks `Compiled.requires`, a list of top nodes, and `Body`
  (314) has no place for one.
- **So a revert from a turn has nothing to be the code of.**
  `loop_to` concludes that the exit is reached with the state `turns
  … r σ`; a path that leaves a turn for a REVERT proves `Reaches m
  (.reverts data)`, which is the conclusion only if the kernel's
  outcome is that revert, and the outcome cannot speak of a body.
- **A loop has one exit.** `stepOk` and `slotStep` (`Loop.lean:200`,
  219) ask for a head whose test is `forkOk` on the counter, the
  counter one less at the back edge, and the same pc. A second exit,
  on a node, is a case the induction does not have.
- **A function always returns.** `FnCode` (`Call.lean:359`) is stated
  for every `Q` and must reach the return address, so no path of a
  function's code can end in a REVERT; `applied` gives a list.
- **The reader's loop** is `Prog.loop` with a `simple` body, and
  `Refine`'s `turn_rel` and `turns_rel` (1952, 1966) carry each
  component against a fixed bound through `turns`.

So for (a): the meaning of a turn becomes one of three things, go on
with a state, stop with a state, or fail with bytes; a function's the
same without the first; and failure is the outcome of whatever holds
it. That is `Lang.lean`'s loop and call (about 120 of its 661 lines),
`Loop.lean`'s two theorems and what they rest on (about half of 500),
`FnCode` and `call_to`, `Refine`'s loop and requirement parts, and
the reader's `Prog`. The rules for one instruction, a fork, a choice
and a jump by a table are used as they are. Not a small change, and
not a new checker.

**(b) does not extend the memory there is; it is a second one beside
it.**

- A place is literal. `Place` (`Check.lean:145`) is a literal offset,
  an offset past a parameter (for results at an address), one of two
  literal offsets by a bit, or gone. `Seg` has a literal length.
  `memSub`, `retagOk` and `memKept` accept literal places only
  (`segSub`, `Check.lean:883`: `| _ => false`).
- Memory is the writes made. `MemOk` (`Sound.lean:438`) promises what
  the latest remembered write reaching an address says of it. Nothing
  says "these words are that value", for a value that changes by a
  write at a place computed, and nothing says where a region of a
  length not known lies or that two do not overlap.
- No fact relates two values of a run. Every `Tag` (`Check.lean:35`)
  ties one slot to one node or parameter with literal constants; a
  bound is a numeral (`Tag.val id bound`, `Lin.bound` in
  `Refine.lean:186`), and the only arithmetic that makes one is a
  table's entry and the sums and products of `Refine`. `u <= i` can
  be said nowhere.
- A state's length is in the kernel: `loopEnv size σ r` with `size =
  next.length` (`Lang.lean:321`, 361).

So for (b): arrays are a kind of value the graph does not have (a
node that is an array, with its size), a kind of place the checker
does not have (a region whose start and size are values of the run,
its words the array's, regions apart from one another), and, to leave
out a check of an index, a kind of fact it does not have (one value
at most another). The write list stays for what it serves today:
scratch for a hash, tables, values kept past the stack. The new part
is of the size of the memory proofs there are (about 1,000 lines of
`Sound.lean`, 211 of `Loop.lean`, 286 of `Frame.lean`, 124 of
`Call.lean`), by that comparison and no closer count.

Neither answer is "a little is changed". Neither throws away the
lower check, `Sound.lean`, the forks, or the upper check's facts
about one node.

### The first design's structures, held to the measure

| Structure in the first design | What the source must write | What a person would write | A limit of the source, or a choice of the code | The general form, and what it takes |
|---|---|---|---|---|
| An array: `Arr k` of 2^k words, a count beside it, `at` and `put` with the index modulo 2^k | a capacity that is a power of two at or above a bound found by hand, `zeros k`, a count carried along | `Array Nat`: `Array.replicate n 0` with `n` a value of the run, `a[i]!`, `a.set! i v`, `a.size` | A limit of the source, and a meaning in `Plain.lean` chosen for the checker (a read out of range gives another entry). The capacity's power of two is one function's number in the language | Lean's own `Array` is the meaning: a read out of range is 0, a write out of range changes nothing, the size is a value. `Plain.lean` gains nothing for it. `Lang.lean` gains array values once. The code allocates; whether it checks an index is below |
| A choice of values in a turn: `choose c x y`, both sides computed | every `if` as a value, no statement under a condition, no failure on one side | `if c then … else …` with assignments and `throw` on a side | A limit of the source: work on a side cannot be skipped and a side cannot fail. Mask or jump should be the code's | `if` in the source; the reader joins what both sides assign; the optimizer lays a join as a mask where both sides are values already computed and as a jump where a side does work or can fail. The rules are there (`forkVal`, `choose` inside `loop_to`); the reader's join and the layout are not |
| A revert in a loop: an error's number in the state, a requirement after | `err` threaded through every state and result, the numbers invented, one `require` an error after the loop | `throw` (a `require`) where the condition is | A limit of the source, and it fixes the failing path's gas: held-out A's three losing rows (1.29 to 2.6 times the library) are this | `throw` in the source. Failure is part of what a turn and a function mean (above). Then the code is a choice: a flag and one test after the loop (the first design's code, now made by the optimizer, with a theorem that the two forms agree), or a REVERT where it happens, which needs the loop's and the function's rule to allow that exit |
| A loop until: `iterateWhile count s stop step` | a count on every such loop, `stop` and `step` as two functions of the state | `for … in [a:b]` with `break` or `return`; or a function that calls itself, with `termination_by` | Partly neither. A Lean function is total, so a loop with no bound cannot be written in Lean at all: the bound, or the proof that the loop ends, is Lean's, not the EVM's and not the tool's. What is the tool's is the shape (`iterateWhile`, the test before the turn only) | Lean's `for` over a range with `break`, read as it is; and a recursive definition whose equation is a loop, tied by its equation lemma and an induction (no trusted line). A bound in a source is then that function's own (255 in `_calculateInvariant`, written by its authors; 2^32 for a counter of 32 bits) and no number is in the language. The code keeps a counter, about 13 gas a turn: leaving it out needs either gas in the model or the source's proof that the loop ends carried to the check; not proposed |
| A hash of a length the call gives: a choice among five lengths | the lengths listed (five, or seven), by the function's own bound | the hash of the digest and of that many bytes of the call's data | A limit from one function's numbers, in the source | A hash's parts may be a range of the call's data, or of an array, with its start and length values of the run. `Lang.lean`: a part's kind, about 10 lines, once. The checker: a copy of a length that is a value, into a region, which is (b)'s kind of place |
| One artifact for a configuration | the configuration a Lean constant, the kernel read at one value | a function of the configuration, as the Solidity's code is with its immutables | A choice of the code presented as the source's shape: the reader working out a configuration's branches is specialization | The function takes the configuration as arguments. Where they come from is packaging: appended to the call's data by the contract that holds them (nothing changes in any file; a few hundred gas), or constants written into the code at deployment (the code a function of them: a change to the checker's table of instructions, not looked at). Specializing to one value stays possible and is then the optimizer's |
| A loop inside a loop: in a function the outer body calls (as today) | a function invented for each inner loop | nested `for` | A limit of the source, of the reader's (`it is inside a loop's body: put it in a function`) | The reader makes the function. `loopsBelow` already has a body see the bodies before it |
| A requirement in a called function: none (as today) | conditions returned beside values, required by the caller | a function that requires where it stands | A limit of the source (`computeSwapStep`'s 14 requirements moved) | A function may fail (above); `FnCode` allows the exit |

**Who proves an index is in range**, with Lean's meaning for an array
in the source. Three ways, all the code's, none the source's:

1. *The check says it.* An index that is a loop's own counter, under
   a count that is the array's size node, is in range by the two
   facts the checker has (`exact`, `pred` on the counter) and one it
   would gain (a size is a node). No search. This covers every loop
   over an array from end to end: the leaves, the batch inverses, the
   folds, the basis and the sum of the last layer.
2. *An invariant, found by the optimizer and checked.* `Refine`'s
   bounds cannot carry `u <= i`: a bound there is a numeral for one
   node. It needs a new fact, one value plus a constant at most
   another (`x + c <= y` over nodes, parameters and sizes), kept in
   the checker's state beside the tags; rules that make one (the side
   of a fork on `lt`, a value that is another plus a constant or plus
   a bit) and that join two; and at a back edge, each fact about the
   state shown again of the next state, as `slotStep` does for a
   slot. The optimizer proposes the facts, the checker follows single
   steps. This is the Merkle layer (`out <= i`, `i <= len`, `len <=
   size`), the duplicates dropped (`u <= i`), the sort (`j <= i`).
   Not designed further; 100 to 200 lines of check and 300 to 600 of
   proof is a guess from the size of the forks' part of `Sound.lean`,
   not a count.
3. *The code checks.* A comparison and a jump to the path that gives
   the default: DUP, PUSH, LT, PUSH, JUMPI, 22 gas by the prices of
   the five. In WideFib's second fixture the accesses that 1 does not
   cover are about 5,600 (the Merkle layer's six a turn over the 874
   turns measured, 5,244; the sort, the duplicates and the rebuild
   about 350, estimated from their counts): 123,000 gas, 9% of
   1,364,723, if each is checked. At the prices the first design
   used (16 a read, 6 a write) the Merkle layer alone is 66,000, 5%.
   The hand-written turn below is 336 to 349 gas against the Yul's
   429 to 444: six checks, 132 gas, lose that; two (one for `i + 1`,
   one for `out`, which needs way 2's reasoning anyway) keep 12% of
   it.

So way 1 costs nothing and goes in with arrays; way 3 is always
right and is what a first stage emits; way 2 is what makes the hot
loop win and is a stage of its own.

### The general form tried on other functions

The eight of the README's table of what waits, and the six of this
verifier, written in the general form: Lean's `do`, `for … in`, `if`,
`break`, `return`, `throw` in `Except`, `Array`, recursion. Words are
numbers with `Plain.lean`'s operations as today. Four of the eight are
not on disk and are sketched from the summaries `testing.md` has, or
from memory of the library: marked.

```lean
-- SHA1.sol, one block (from a summary; not on disk)
def block (h : Array Nat) (cd : Call) (at : Nat) : Array Nat := Id.run do
  let mut w := Array.replicate 80 0
  for i in [0:16] do w := w.set! i (word32 cd (at + 4 * i))
  for i in [16:80] do
    w := w.set! i (rol 1 (wxor (wxor w[i-3]! w[i-8]!) (wxor w[i-14]! w[i-16]!)))
  let mut (a, b, c, d, e) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!)
  for i in [0:80] do
    let (f, k) :=
      if i < 20 then (wor (wand b c) (wand (wnot b) d), 0x5a827999)
      else if i < 40 then (wxor (wxor b c) d, 0x6ed9eba1)
      else if i < 60 then (wor (wor (wand b c) (wand b d)) (wand c d), 0x8f1bbcdc)
      else (wxor (wxor b c) d, 0xca62c1d6)
    (a, b, c, d, e) := (add32 (add32 (rol 5 a) f) (add32 (add32 e k) w[i]!), a, rol 30 b, c, d)
  return #[add32 h[0]! a, add32 h[1]! b, add32 h[2]! c, add32 h[3]! d, add32 h[4]! e]

-- MerkleProof.processMultiProof, as OpenZeppelin has it
def processMultiProof (proof flags leaves : Array Nat) : Except Rev Nat := do
  if leaves.size + proof.size ≠ flags.size + 1 then throw invalidMultiproof
  if flags.size > 0 then
    let mut hashes := Array.replicate flags.size 0
    let mut (leafPos, hashPos, proofPos) := (0, 0, 0)
    for i in [0:flags.size] do
      let mut a := 0
      if leafPos < leaves.size then a := leaves[leafPos]!; leafPos := leafPos + 1
      else a := hashes[hashPos]!; hashPos := hashPos + 1
      let mut b := 0
      if flags[i]! ≠ 0 then
        if leafPos < leaves.size then b := leaves[leafPos]!; leafPos := leafPos + 1
        else b := hashes[hashPos]!; hashPos := hashPos + 1
      else b := proof[proofPos]!; proofPos := proofPos + 1
      hashes := hashes.set! i (commutativeKeccak a b)
    if proofPos ≠ proof.size then throw invalidMultiproof
    return hashes[flags.size - 1]!
  else if leaves.size > 0 then return leaves[0]!
  else return proof[0]!          -- Solidity panics on an empty proof; here 0: see below

-- the NTT (from a summary; not on disk): 512 coefficients in place
def ntt (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  let mut (len, k) := (256, 0)
  for _ in [0:9] do                         -- while len >= 1; len halves
    for start in [0:512:2 * len] do
      k := k + 1
      for j in [start:start + len] do
        let t := Mod.mul q roots[k]! a[j + len]!
        a := a.set! (j + len) (Mod.sub q a[j]! t)
        a := a.set! j (Mod.add q a[j]! t)
    len := len / 2
  return a

-- FixedPointMathLib.rpow, as Solady has it
def rpow (x y b : Nat) : Except Rev Nat := do
  let mut z := wmul b (wiszero y)
  if x ≠ 0 then
    z := if wand y 1 = 0 then b else x
    let half := wshr 1 b
    let mut (x, y) := (x, wshr 1 y)
    for _ in [0:256] do                     -- for { } y { }: a bound, or recursion
      if y = 0 then break
      let xx := wmul x x
      let xxRound := wadd xx half
      if wlt xxRound xx ≠ 0 ∨ wshr 128 x ≠ 0 then throw rpowOverflow
      x := wdiv xxRound b
      if wand y 1 ≠ 0 then
        let zx := wmul z x
        let zxRound := wadd zx half
        if (wdiv zx x ≠ z ∨ wlt zxRound zx ≠ 0) ∧ x ≠ 0 then throw rpowOverflow
        z := wdiv zxRound b
      y := wshr 1 y
  return z

-- invMod of witnet's EllipticCurve (from memory of the library; not on disk)
def invMod.go (pp q newT r x : Nat) : Nat :=
  if x = 0 then q else
    let t := r / x
    invMod.go pp newT (waddmod q (pp - wmulmod t newT pp) pp) x (r - t * x)
termination_by x                            -- r - t * x = r % x < x

def invMod (x pp : Nat) : Except Rev Nat := do
  if x = 0 ∨ x = pp ∨ pp = 0 then throw invalidNumber
  return invMod.go pp 0 1 pp x

-- StableMath._calculateInvariant (from a summary; not on disk)
def calculateInvariant (amp : Nat) (balances : Array Nat) : Except Rev Nat := do
  let n := balances.size
  let mut sum := 0
  for b in balances do sum ← checkedAdd sum b
  if sum = 0 then return 0
  let mut inv := sum
  for _ in [0:255] do
    let mut dP := inv
    for b in balances do dP ← divDown (← checkedMul dP inv) (← checkedMul b n)
    let prev := inv
    inv ← newton amp n sum dP inv           -- the library's one long expression
    if inv > prev then (if inv - prev ≤ 1 then return inv)
    else if prev - inv ≤ 1 then return inv
  throw stableInvariantDidntConverge

-- FreshCryptoLib's P-256 product (from a summary; not on disk)
def mulmuladd (qx qy u v : Nat) : Except Rev Nat := do
  let mut table := Array.replicate 16 infinity      -- [i]G + [j]Q, two bits each
  for i in [1:16] do table := table.set! i (entryOf qx qy i table)
  let mut acc := infinity
  for k in [0:128] do
    acc := double (double acc)
    let idx := twoBits u v (127 - k)
    if idx ≠ 0 then acc := addPoint acc table[idx]!   -- a turn adds, or not
  return (← affineX acc)                    -- an inverse: the modexp precompile

-- SwapMath.computeSwapStep, as Uniswap has it: its first statements
def computeSwapStep (cur target liquidity remaining feePips : Nat) : Except Rev (Nat × Nat × Nat × Nat) := do
  let zeroForOne := cur ≥ target
  let exactIn := sge remaining 0
  let mut (next, amountIn, amountOut) := (0, 0, 0)
  if exactIn then
    let lessFee ← mulDiv remaining (1000000 - feePips) 1000000       -- requires inside
    amountIn ← if zeroForOne then getAmount0Delta target cur liquidity true
               else getAmount1Delta cur target liquidity true
    if lessFee ≥ amountIn then next := target
    else next ← getNextSqrtPriceFromInput cur liquidity lessFee zeroForOne
  else
    …                                       -- and so on, a statement for a statement

-- _sampleQueryPositions: the sort, and the duplicates dropped
  for i in [1:n] do
    let key := raw[i]!
    let mut j := i
    for _ in [0:i] do                       -- while (j > 0 && raw[j-1] > key)
      if j = 0 ∨ raw[j-1]! ≤ key then break
      raw := raw.set! j raw[j-1]!
      j := j - 1
    raw := raw.set! j key
  let mut nUnique := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[i-1]! then nUnique := nUnique + 1
  let mut pos := Array.replicate nUnique 0
  let mut u := 0
  for i in [0:n] do
    if i = 0 ∨ raw[i]! ≠ raw[i-1]! then
      pos := pos.set! u raw[i]!
      u := u + 1

-- _verifyInPlacePtr: one layer
  let mut (i, out) := (0, 0)
  for _ in [0:len] do                       -- for {} lt(i, currLen) {}
    if i ≥ len then break
    let idx0 := pos[i]!
    let hash0 := hash[i]!
    let mut parent := 0
    if i + 1 < len ∧ wxor idx0 1 = pos[i+1]! then
      parent := node hash0 hash[i+1]!
      i := i + 2
    else
      if wit ≥ witEnd then throw merkleWitnessTooShort
      let w := cd wit
      wit := wit + 26
      parent := if wand idx0 1 = 0 then node hash0 w else node w hash0
      i := i + 1
    pos := pos.set! out (wshr 1 idx0)
    hash := hash.set! out parent
    out := out + 1

-- M31.batchInvInPlace
def batchInv (vals : Array Nat) : Except Rev (Array Nat) := do
  let n := vals.size
  if n = 0 then return vals
  if n = 1 then return vals.set! 0 (← inv vals[0]!)
  let mut (vals, acc, pre) := (vals, 1, Array.replicate n 0)
  for i in [0:n] do
    pre := pre.set! i acc
    acc := mul acc vals[i]!
  let mut invAcc ← inv acc                   -- reverts on zero
  for k in [0:n] do
    let i := n - 1 - k
    let v := vals[i]!
    vals := vals.set! i (mul invAcc pre[i]!)
    invAcc := mul invAcc v
  return vals

-- KeccakChannel.drawTwoSecureFelts
  for n in [nDraws:2 ^ 32] do               -- for {} 1 {}: the counter has 32 bits
    let h := keccakOf [(digest, 0, 32), (n, 28, 4), (0, 31, 1)]
    if accepted h then return (felts h, n + 1)
  throw noDraw                              -- the Solidity never comes here

-- CircleDomain.indexToPointFast
  let mut (idx, px, py, started, win) := (wand idx 0x7fffffff, 1, 0, false, 7)
  for _ in [0:8] do                         -- for {} idx {}
    if idx = 0 then break
    let nib := wshr 28 idx
    if nib ≠ 0 then
      let (gx, gy) := (genX[16 * win + nib]!, genY[16 * win + nib]!)
      if !started then (px, py, started) := (gx, gy, true)
      else (px, py) := (sub (mul px gx) (mul py gy), add (mul px gy) (mul py gx))
    idx := wand (wshl 4 idx) 0xffffffff
    win := win - 1
```

Where each leaves its original, and why:

| Function | A statement for a statement | Where it is bent in the general form | In the first design |
|---|---|---|---|
| SHA1, a block | yes, by the summary | nothing found. The bytes of any length and the padding were not sketched | written, bent: a capacity of 128 for 80, the four `f` all computed each turn, a state of 21 words past the stack until values are kept in memory in a loop |
| `processMultiProof` | yes | nothing in the function. `proof[0]` on an empty proof panics in Solidity and is 0 here: a source that wants the panic writes a checked read that throws, which the form has | **not written**: `hashes` has the call's length |
| the NTT | yes, by the summary | `while (len >= 1)` as nine turns (Lean); the roots are another contract's code, here constants | written, bent: the two inner loops in two functions |
| `rpow` | yes | `for { } y { }` as 256 turns with `break`, or as a recursion on `y` (Lean) | written, bent in three places as in the held-out attempt: a count, a flag for the two reverts, `choose` with the product always computed |
| `invMod` | yes | nothing: the recursion is the loop and its `termination_by` is the reason it ends | written, bent: a count invented for Euclid's algorithm |
| `_calculateInvariant` | yes, by the summary | nothing found: 255 is the library's own | written, bent: a flag for having converged, the inner loop in a function |
| P-256's product | the table and the loop, by the summary | the inverse at the end is the modexp precompile: **not written** in either. An array of points is an array of pairs, which the form must take or it becomes two arrays | **not written** (the precompile); the turn's `if` as `choose` with the sum always computed |
| `computeSwapStep` | yes | nothing in the source. It needs the reader to join an `if`'s sides before what follows (30,600 ends without) and values kept in memory where a kernel branches and calls | **not written** in the library's shape: a requirement in a called function, an `if` with statements |
| the sort and the duplicates | yes | `while (j > 0 && …)` as `i` turns with `break` (Lean) | written, bent: capacity 32 for 31, `insert` a function, the write to `pos` as a write of what is there |
| a Merkle layer | yes | `for {} lt(i, currLen) {}` as `len` turns with `break` (Lean). The Yul's `errCode` and `break` are a `throw`: the same outcome said shorter | written, bent: `err` in the state, the pair and the witness both read each turn, a function for the layer |
| `batchInvInPlace` | yes | nothing | written, bent: capacity, the zero as a second result |
| `drawTwoSecureFelts` | yes | `for {} 1 {}` as the 2^32 values of its counter, and a `throw` after them that the Solidity does not have (Lean: a function is total) | the same bound, in `iterateWhile` |
| `indexToPointFast` | yes | `for {} idx {}` as 8 turns with `break` (Lean) | written, bent: the table through a function, a window whose digit is 0 multiplied by (1, 0), no early end |

In the general form the bends that remain are of three kinds, none of
them the tool's:

1. **A loop with no bound** is a bounded `for` with `break`, or a
   recursion with the reason it ends: six of the fourteen. A Lean
   function is total. Where the bound is not the function's own
   (`rpow`'s 256, the sort's `i`) it is still a number a person sees
   at once; where none exists (`drawTwoSecureFelts`) the source says
   what the Solidity leaves to the gas.
2. **What the language does not hold**: a precompile (P-256's
   inverse), another contract's code (the NTT's roots), storage.
3. **Solidity's own checks**: an array read out of range panics in
   Solidity and is 0 in Lean. A source says which it means: `a[i]!`,
   or a read that throws.

Not looked at, and bends of today's source that both designs keep: a
word is a number with named operations (`wadd`, not `+`), and the
Yul's packed words are written as residues by decision.

### The two ways side by side

| | The first design | The general form |
|---|---|---|
| The source | `Arr k`, `at`, `put`, `zeros`, `iterateWhile`, `choose`, `err`, a function for an inner loop, one configuration | Lean's `do`, `for`, `if`, `break`, `return`, `throw`, `Array`, recursion; the configuration an argument |
| `Plain.lean` | 13 lines more, and a meaning for an index chosen for the checker | the bytes of a revert as the error of `Except`, about 5 lines; arrays and loops are Lean's own |
| `Lang.lean` | 33 lines more | the meaning of a turn and of a call rewritten (go on, stop, fail), array values, a hash's parts: 150 to 250 lines changed, counted from the 120 that say a loop and a call today |
| Do the trusted files change again | yes: a real array, a requirement in a loop, a requirement in a function each come later with their own lines, and `Arr`'s meaning is then a second one beside Lean's | no, if the meaning is right the first time: that is the risk of this column |
| New rules of the checker | a stretch at a literal place (`cat`, `cput`, `arrStep`), `selOk`, `cslot` on a parameter | a region whose place is a value (the same three rules over it, and its allocation), an exit of a loop on a node and on a failure, a function that fails, a fact that one value is at most another, `selOk` |
| Lines to WideFib whole, counted | 2,700 to 4,500 | 6,000 to 10,500: the meaning and its theorems restated 800 to 1,300; regions 950 to 1,650; the fact between two values 400 to 800; `Refine` 400 to 700; the reader of `do` with joins 1,000 to 1,800; the optimizer 1,200 to 2,200; `Gen` 600 to 1,000; the source and the scale as in the first design 650 to 1,050 |
| Doubled | 5,400 to 9,000 | 12,000 to 21,000 |
| Counted from | the sizes named in the first design | `Loop.lean` 500, `Call.lean` 881, the memory proofs 1,470, `Read.lean` 1,066 and `Expr.lean` 1,925, `Gen.lean` 3,930: each new part as a fraction of the file it is like. No part is designed to its proofs |
| Of the eight that wait, written afterwards in their library's shape | none. With bends: SHA1, the NTT, `rpow`, `invMod`, `_calculateInvariant`; not `processMultiProof`, `computeSwapStep`, P-256 | seven but P-256 (the precompile): `computeSwapStep` and SHA1 once values are kept in memory where a kernel branches and loops, which both ways need |
| The largest risk | the trusted meaning is replaced within months, and every theorem stated on it with it | the reader: `do` with assignments under `if` needs joins, and the one time a join was wanted (`computeSwapStep`) the reader read 30,600 ends. Then the regions' proofs, of which nothing is written |

**A way between**: the trusted meaning and the source's shape general
from the first stage, the range the optimizer and the checker accept
widened stage by stage, and a source outside the range refused with
its reason. The first design's code is not lost in it: a flag for a
failure, a mask for an `if`, a region at a fixed place are what the
early stages emit. The stages, each ending in a piece compared with
its baseline:

| | Stage | Accepted at its end; refused with a message | Built and proved | Compared with | Trusted | Lines, counted | Doubled |
|---|---|---|---|---|---|---|---|
| 1 | The meaning, once: a turn and a call that go on, stop or fail; array values; a hash's parts. Every artifact there is rebuilt byte for byte under it. The reader reads `for` with `break`, `if` and `throw` in a turn. The code: a failure as a flag tested after the loop, an `if` as a mask | accepted: a turn whose `if`s join values and whose failures carry fixed bytes. Refused: `an array`; `a branch in a turn that does work on one side`; `a function that requires` | held-out A's `_verify` and `rpow` in their library's shape; `drawFelt` | the incremental tree's `_verify` (the three losing rows still lose), Solady's `rpow`, the channel's draw | `Lang.lean` 150 to 250, `Plain.lean` 5: the only time | 2,000 to 3,300 | 4,000 to 6,600 |
| 2 | A failure where it happens: a REVERT from a turn and from a function | accepted: a requirement in a called function. | `_verify`'s three rows; `mulDiv` and `mulDivRoundingUp` as their library writes them, called | A's three losing rows; `FullMath` | none | 500 to 900 | 1,000 to 1,800 |
| 3 | Arrays: a region for each, allocated outside any loop, passed to functions and loops; an index checked by the code unless it is the loop's counter under the array's size | refused: `an array made in a turn`; `an array of pairs` | the queries sampled, sorted and made unique; `batchInv`; `processMultiProof` | `_sampleQueryPositions`, the batch inverses, OpenZeppelin's `processMultiProof` | none | 1,600 to 2,700 | 3,200 to 5,400 |
| 4 | The fact that one value is at most another, found by the optimizer and checked; a jump for an `if` that does work; values kept in memory where a kernel loops, branches and calls | accepted: every `if` | a Merkle layer and `merkle`; `computeSwapStep` as its library writes it | `verifyTraceFromCalldata`; Uniswap's `SwapMath` | none | 1,200 to 2,300 | 2,400 to 4,600 |
| 5 | Nothing new in the language: the quotients, FRI | | `answers`, `friLayer` | the stretches | none | 400 to 600 of source | 800 to 1,200 |
| 6 | The reader's scale, one file a function, the cut in two contracts if needed | | `WideFibVerifier.verify`, whole | 1,364,723 to 3,261,271 | none | 300 to 700 | 600 to 1,400 |

That is 6,000 to 10,500 counted and 12,000 to 21,000 doubled, the
general form's own figures: the way between does not make it cheaper,
it puts a baseline's comparison at each step and makes the trusted
change one step. Stage 1 is the dear one and has the least to show
for it: three small functions, one of which still loses.

**What I recommend: the way between**, for these reasons and against
these doubts.

- The first design's saving is real, about half the lines to WideFib,
  and it is spent on a meaning that the second verifier already
  outgrows: Tornado's `computeMultiPointFriAnswers` appends where the
  data says and searches with an early return, and its arrays have
  the specs' lengths.
- Of the eight functions that wait, the first design writes none in
  its library's shape. A tool for what a `pure` function may compute
  that asks for `err` and `Arr 5` has moved the difficulty to its
  user.
- The trusted files are the one part that cannot be iterated on
  cheaply: each change restates every theorem. Getting the meaning
  general first is the expensive order for the code and the cheap one
  for what is read.
- The doubts. Stage 1 writes the meaning of arrays two stages before
  anything uses it; it should come with kernels under `tests/` whose
  values are checked by `decide`, or the meaning waits for stage 3
  and the trusted files change twice. The reader's joins are untried.
  And the gas: the two tests below say that outside arithmetic the
  margin over the Yul is thin, 20% on the Merkle turn with jumps and
  nothing on the last layer, so the verifier whole may come out near
  the baseline's gas and not far under. What the move buys is the
  theorem.

### Two cheap tests

**The hot loops, by hand.** Each turn written in instructions as the
optimizer could at best emit them, assembled by a script of the
held-out directory (`tools/asm.pl`, `hot/*.asm`) and run in revm; gas
a turn is the difference of two runs of 16 and 48 turns (32 and 64
for the polynomial) over the turns between. The two Merkle programs
give the same memory on every input tried, and the polynomial's sum
agrees with a direct computation. The baseline's figures are from
`tools/prof`, the gas of the offsets of one function by how often
each ran (`_verifyInPlacePtr`: 874 turns in the second fixture, 802
with a witness and 72 pairs; `evalLinePolySwar`: 19 points of 64
coefficients). No index is checked in any of them, as in the Yul.

| A turn | The Yul, by solc | By hand, a jump where the Yul jumps | By hand, no jump but the loop's |
|---|---|---|---|
| Merkle layer, a node and a witness | 429 or 444 (the position even or odd) | 349 or 336 | 399 |
| Merkle layer, a pair | 359 | 291 | **399, loses** |
| Merkle layer, the second fixture's mix | 437 (381,679 over 874, the layers' own code in it) | 338 | 399 |
| the same with each of six accesses checked (22 gas, by the prices; not run) | | **470, loses** | **531, loses** |
| the same with two checks | | 382 | **443, loses** |
| last layer, a coefficient of the sum | 135 | **186, loses** (four residues, four accumulators) | |
| last layer, an entry of the basis | 105 | 81 | |
| last layer, a coefficient's limbs taken out once | 245 (`packLinePolySwar`, 15,676 over 64) | 154 | |
| last layer, a point of 64 coefficients | 16,983 (322,672 over 19) | 16,994 and the point's few instructions outside the loops (64 x 185.8 + 63 x 81, computed from the two rows) | |

- The Merkle turn wins by 22% with jumps and by 9% with a mask, and a
  pair loses with a mask: a mask reads the witness and the neighbour
  both and orders the pair by arithmetic. The choice between mask and
  jump is worth 61 gas a turn here, so it is the optimizer's to make
  and not the source's.
- Index checks decide it: six lose all of it, two keep 12%. The fact
  between two values is what the hot loop's gain rests on.
- The last layer does not win. The sum over residues is four products
  and four accumulators where the Yul packs two residues to a word;
  the basis is cheaper by hand; a point comes out the same. Half of
  FRI's gas is this function.
- Not tuned: a pointer for an index would save about four
  instructions a Merkle turn. Not measured: the code solc would make
  of the same Yul alone, outside its contract.

**`hash2`'s proof file, with the profiler.** `lean -Dprofiler=true` on
`Hash2Artifact.lean`, twice, alone under the watch: 114 s both times,
3.78 and 3.82 GB at the most. The 276 s of the first build was
through `lake build` and was not seen again; why it was longer is not
known.

| Part | Time | Memory |
|---|---|---|
| import, and elaborating the file's literals (the code, 2,430 nodes, the tries) | 7 s and 13 s | 2.56 GB by the 18th second |
| the table of instructions, 17 pieces of 1,024 bytes | 1.33 to 1.70 s each, 27 s | flat at 2.65 to 2.69 GB |
| 26 segments of 400 steps | 0.66 s rising to 1.57 s, 27 s | flat |
| `src_ok`: the source's kernel against its trie | 13.2 s, one check | 2.69 to 3.81 GB: the peak is here |
| six groups of facts | 1.24 to 1.65 s each, 9 s | flat |
| `modulus_ok`, the requirements, the rest | 3.2 s, 4.2 s | |
| all checks by the kernel | 84 s | |

- A third of the checking is the table, linear in the code: 1.55 s a
  kB. A third is the segments, and a segment does get dearer as
  writes are remembered, 2.4 times from the first to the last: the
  919 writes cost about 12 of the 27 s, not the bulk the first design
  supposed.
- The peak and the one slow check is `src_ok`, where the kernel
  evaluates `compile hash2Checked.kernel`: the reader's `Prog.comp`
  over 2,006 bindings. The same function is what `f.checked`
  evaluates (`Prog.checked` calls `comp` twice, `Expr.lean:811`),
  which for 20,120 bindings was not done after 690 s: ten times the
  bindings, more than fifty times the time. So the place that is not
  linear is `Prog.comp` as the kernel reduces it, and every artifact
  of a function pays it twice in the reader and once in its proof
  file. Which line of it was not found by reading: for a chain of
  `let_` it appends `ra.2 ++ rb.nodes` and counts `n + ra.2.length`
  (`Expr.lean:527` to 677), linear as written; `resAt` walks the
  node list for each result of a loop, which `hash2` does not have.
  The kernel's own way of reducing the nested appends is the
  suspect, and a probe that times `comp` alone at 500, 1,000 and
  2,000 bindings would say.
- For the verifier's estimate: a file of 20 to 28 kB is 31 to 43 s
  of table and as much of segments if its memory is regions and not
  writes, and its source's kernel is small where the source is in
  functions. The first design's 5 to 7 minutes at `hash2`'s rate was
  from a figure that did not repeat; 2 to 3 minutes is the estimate
  now, with the largest process the file that holds the longest
  function.

## The meaning tried before it is built, 2026-12-08

The way between was taken, the narrow way dropped: an index modulo a
capacity and an error's number are not in any design from here on.
Stage 1 changes `Lang.lean` and `Plain.lean` and is not approved yet.
This round asks, without touching the tool, whether the meaning that
would be trusted is right the first time. `formal/` and `src/` did
not change; everything is under `.context/heldout/stwo/verify/`
(its `README.txt` has the commands). No watched run was killed: the
largest process was 6.52 GB (the probe of `Prog.comp`, below).

### `WideFibVerifier.verify` as an ordinary Lean function

Written in the general form's source and not bent toward the reader,
which cannot read it today: `Array` with `a[i]!`, `set!`, `push` and
`size`, `for` with `break`, `throw` where the Solidity reverts, loops
in loops, the configuration an argument. `QM31` is four residues and
the arithmetic is the mathematics.

| Lean (`WideFib/`) | Lines | The Solidity it follows |
|---|---|---|
| `Field.lean`: `M31.{add,neg,sub,mul,square,squares,inv,batchInv}`, `CM31` and its eight, `QM31` and `lo`, `hi`, `add`, `sub`, `neg`, `timesR`, `mul`, `square`, `mulCM31`, `mulM31`, `conj`, `inv`, `fromPartialEvals`, `foldPair`, `limb`, `readCalldataChecked`, `bytes` | 174 | the libraries `M31`, `CM31`, `QM31`, function for function; the SWAR helpers that pack limbs have no counterpart |
| `Channel.lean`: `mixRoot`, `mixU64`, `mixU32s`, `mixFeltsCalldata`, `mixFelts`, `drawHash`, `drawU32sWord`, `drawTwoSecureFelts`, `drawSecureFelt`, `verifyPowNonce` | 78 | `KeccakChannel`, the same names |
| `Domain.lean`: `bitReverse`, `indexToPointFast`, `canonicCircleDomainIndexAt`, `canonicCircleDomainPointBitRevFast`, `circleDomainIndexAt`, `cosetIndexAt`, `doubleXM31`, `doubleXQM31`, `repeatedDoubleXQM31`, `canonicCosetVanishing`; `GenTable.lean` (generated, 46) | 101 | `CircleDomain`; its table of 128 points is two constant arrays |
| `Merkle.lean`: `truncated`, `node`, `verifyInPlace`, `verifyTraceFromCalldata`, `verifyFriLayer` | 107 | `MerkleVerifier`: `_verifyInPlacePtr` and the two entries |
| `Fold.lean`: `foldFirstLayerStep2`, `foldLineCosetsStep2`, `foldFirstLayerStep3`, `foldLineCosetsStep3`, `foldLineCosetsGeneral`, `foldFirstLayerGeneral`, `evalLinePoly` | 215 | `CircleFriFold`: the six folds and `evalLinePolySwar` |
| `Fri.lean`: `LayerMeta`, `rebuildEvals`, `verifyLayerCommitAndRebuild`, `verifyDecommit` | 149 | `CircleFriVerifier`: `_rebuildEvals`, `_verifyLayerCommitAndRebuild`, `verifyDecommit` |
| `Pcs.lean`: `preparePreprocessedQueries`, `sampleQueryPositions`, `computeSinglePointFriAnswers`, `commitAndOpenTrees`, `verifySinglePointValues` | 252 | `PcsVerifier`, the same names with their underscore |
| `Verify.lean`: `Config`, `Config.valid`, `Config.initialChannel`, `verify`, `entry` | 168 | `WideFibVerifier`: the constructor's checks, `verify`; `entry` is what solc's dispatch and decoding do |
| `Proposed.lean`: what `Plain.lean` would gain | 30 | |

1,318 lines with the table and `Proposed.lean`, 1,242 without, for
about 3,400 of Solidity with its comments. Inside a function the
statements follow the Solidity's in order. Not written, because
WideFib does not reach them: `mixBytesCalldata`, `mixTwoFelts`,
`fromPackedChecked` and the packing helpers, `mulWithConjDiff`,
`packSampleSpec`, `verifyMultiPointValues`, `indexToPoint`,
`canonicCircleDomainPointBitRev`, the mixed `QM31` and `M31` sums,
`initGenTable`, the constructor as code, 13 public getters.

**Run in Lean** (`.lake/build/bin/run run`, the hash EthLib's
Keccak-256, under `/usr/bin/time -l`) beside revm (`evm/run.zsh`):

| Fixture | Lean | Time, peak | revm | Gas |
|---|---|---|---|---|
| log8base | accepts | 0.14 s, 7.1 MB | accepts | 1,772,286 |
| log8opt | accepts | 0.05 s, 6.8 MB | accepts | 1,364,723 |
| log14base | accepts | 0.16 s, 11.7 MB | accepts | 3,261,271 |
| log14opt | accepts | 0.12 s, 9.9 MB | accepts | 2,576,704 |

**Values on the way**, taken from the Solidity's run by a trace of
revm (`tools/prof`'s `trace`, `evm/extract.pl`) and from the Lean
function by `run trace`:

| | log8base | log8opt | log14base | log14opt | |
|---|---|---|---|---|---|
| query positions | 31 | 19 | 31 | 22 | identical |
| quotients' answers | 31 | 19 | 31 | 22 | identical |
| folds, every layer | 61 | 19 | 154 | 88 | identical |
| KECCAK256, input and digest, in order | 1,219 | 967 | 2,856 | 2,187 | identical; Lean has one more at the head, the configuration's, which the Solidity did in its constructor |

Every Merkle root, node and leaf is among the hashes, and so is every
word the channel mixes or draws. Which function an MSTORE of the trace
belongs to could not be read from solc's source map under via-IR; the
extraction takes the nearest instruction before it that maps into a
function, and was checked against the hashes' inputs. That is a
heuristic about where a value was found, not about the value.

**Proofs broken.** 58 cases on each fixture, 232 calls, each run on
both sides (`run mutate`, `evm/run.zsh`, `lean/mutants.txt`): the
outcome and the revert's bytes are the same in all 232. They reach 15
errors by name, the revert without data (a call's data malformed, a
value sent) and two calls that both accept (log8opt with fewer
inner layers than it has, where it has none). Function by function
against a forge harness (`unit/`, 83 comparisons, 11,798 calls): 81
the same, and they add `DegenerateOodsPoint`,
`NonCanonicalQueriedM31`, `InvalidPowBits` and `M31ZeroInverse`.

- That comparison found one mistake of the port: the bytes of
  `M31ZeroInverse`. The Solidity writes `0x7b3b6796` by hand in
  assembly, which is the selector of no error it declares; the Lean
  had the selector `cast sig` gives. The Lean now has the Solidity's
  bytes.
- The two that differ: `canonicCosetVanishing` at a log size of 0 and
  `foldFirstLayerGeneral` at a step of 0. The Solidity panics on a
  checked subtraction and the Lean, over `Nat`, returns. No
  configuration the constructor accepts gives either.
- **Never reached, by any input**: `ZeroVanishingEval`,
  `FriLastLayerEvalMismatch` (a last layer changed changes the
  transcript, so the proof fails earlier: it needs a prover),
  `FriInvalidNumLayers` (behind a private function).
- Not exercised either: a duplicate dropped in `sampleQueryPositions`
  (the same lines in `preparePreprocessedQueries` are, by the
  harness); the draw's second try; `rebuildEvals` on leaves not
  packed or a step other than 2; `verifyDecommit` over the folds of
  step 3 and the general one (the folds alone are compared). All four
  fixtures fold by 2 and draw queries that are already distinct.

**Where the source turns from the Solidity**, none of it for the tool:

- A loop without a bound is a `for` over a bound with `break`, since
  a Lean function ends: the draw (2^32 tries, then `throw []`),
  `indexToPointFast` (8), a Merkle layer (the layer's length), the
  counting loops of `rebuildEvals` (the queries), the insertion sort
  (i), `evalLinePoly` (256).
- Memory written in place is a value returned.
- Yul's `errCode` and `break`, raised after the loop, is `throw` at
  the spot.
- A value checked limb by limb in a packed word, and a packed word
  itself, is residues.
- Two paths that compute one thing are one: a leaf of at most 32
  bytes hashed from the stack or copied, the fast path for 8 columns,
  `packLinePolySwar`.
- The immutables are `Config`, and the channel's first digest is
  hashed in the call.
- Sizes, indices and offsets are `Nat` with `+`, `*`, `-`; words use
  `Plain.lean`'s operations. The reader takes neither `+` on `Nat`
  nor a bound that would let it be an ADD today.

**Inputs on which the two differ**:

- a configuration the constructor refuses (the two panics above);
- another selector: the 13 getters answer, `entry` reverts;
- 2^32 draws that all fail: the Solidity runs out of gas, the Lean
  reverts without data;
- gas: the Lean function has none;
- a read past an array's end and a checked operation that would
  panic: each site was read and argued out of reach for an accepted
  configuration. **Read, not proved.**
- a value that is not canonical: checked at every entry before any
  arithmetic, on both sides, with the same error;
- a call's data of 2^255 bytes or more, where the Solidity's `slt`
  would differ: no chain has one.

This function is what the final theorem would be about. What it does
not say is on that list.

### The meaning, written out

`verify/Scratch/Next.lean`, 292 lines, 178 of them definitions: what
`Lang.lean` would say. `Node.old` stands there for the 22
constructors of today, which keep their lines; in the file the new
ones are added to `Node`.

- **A value** is a word and an array, in two lists side by side: a
  node that is a word is the empty array, one that is an array is the
  word 0. Arrays have Lean's meaning: a read past the end is 0, a
  write past the end changes nothing, a size is a number.
- **Array nodes**: `anew`, `alit`, `amk`, `aset`, `apush`, `aite`,
  `avar`, `aget`, `alen`.
- **A hash** takes parts: bytes of a word at a fixed place (today's),
  bytes of the call's data at an offset and of a length that are
  nodes, entries of an array from a node on, a node's count of them,
  each as its last `width` bytes.
- **A turn** goes on, stops or fails (`Step`); `turns` ends `done` or
  `failed`; a call returns or fails (`Ended`). A body has its own
  requirements and, for a loop, a node that says this turn is the
  last.
- **A requirement** is one of three: a node is not zero, else these
  bytes and these nodes' words; the loop or the call a node names did
  not fail, else what it failed with; the same asked only where a
  node is not zero.
- A loop's state and a function's arguments and results are words and
  arrays (`loopW`, `loopA`, `callW`, `callA`).

**Today's meaning is its special case: proved.**
`Scratch/Special.lean`, 123 lines, built the first time,
axioms `propext` and `Quot.sound`:

```lean
theorem outcome_old (k : Adder.Compiled) (cd : Call) :
    (up k).outcome cd
      = Adder.outcomeOf k.modulus cd (Adder.loopsOf k.modulus cd k.bodies)
          Adder.noEnv k.nodes k.outs k.requires
```

with `turn_old`, `turns_old` and `applied_old` under it: a body with
no stop and no requirement always goes on, and a function without one
always returns. This is the ground for "every artifact is rebuilt
byte for byte". What it does not cover: `up` wraps each node in
`old`. In `Lang.lean` the new constructors sit beside the old, so the
theorem there is about a kernel none of whose nodes is new, and it
has yet to be stated in that form.

**Four functions moved by hand** (`Scratch/Four.lean`): each written
as the plain function its library has, and as a kernel of the new
form.

| Function | What of the new meaning it takes | Nodes | Samples, by `#guard` and by `decide +kernel` |
|---|---|---|---|
| Solady's `rpow` | a loop that stops, a failure in a turn with fixed bytes | 53 | 12 |
| held-out A's `_verify` | a revert at the spot inside a loop, a hash of parts | 31 | 10 |
| the insertion sort and `unique` | arrays in a loop's state, a loop in a loop, a stop | 77, five bodies | 9 |
| a Merkle layer | arrays read and written at computed places, a loop on a condition, a failure in a turn | 82 | 9 |

All agree. `Scratch/FourKernel.lean` states the four by
`decide +kernel`: 8.38 s, 1.66 GB for the file. A sample is not a
proof that the function is the kernel: that proof is the reader's.

**`verify`'s structures held to the meaning, one by one.** Four were
missing from the first writing and were added, and the special case
proved again: an array chosen by an `if` (`aite`), an array of values
computed (`amk`), `push` (`apush`), and a loop or a call on a side
not taken, which must not fail the call (`ranIf`). After them, no
structure of `verify` is without a meaning. What stays, and is not
the meaning's:

- an array of structures (`Array QM31`, `Array LayerMeta`): the
  reader makes it arrays side by side or one array with a stride; a
  hash of such an array then wants the stride in its part;
- `Nat` arithmetic needs a bound to become an ADD or a MUL;
- an array's size needs a bound for there to be code at all, since
  the model has no gas and an address is a word. In `verify` every
  size comes from a 16-bit count of the proof or from the
  configuration, so `Config` unbounded needs `Config.valid` as a
  requirement or the configuration read as bytes;
- `Outcome.returns` returns words, no array: not needed here;
- `n % 0` is `n` in Lean and 0 in the EVM: only constants here.

**What a reader of the verifier's theorem gains.** A function read
from an ordinary function is stated on the function, `Plain.lean` and
`Evm.lean`; the kernel is checked by Lean's kernel and not read. So
of `Next.lean` such a reader reads nothing, and of `Plain.lean` five
definitions, seven lines without their comments:

```lean
abbrev May := Except (List Nat)
def Outcome.of : May (List Nat) → Outcome
  | .ok out => .returns out
  | .error data => .reverts data
def dataBytes (cd : Call) (o n : Nat) : List Nat := bytesAt cd.data o n
def lowBytes (n w : Nat) : List Nat := (wordBytes w).drop (32 - n)
def keccakBytes (cd : Call) (bytes : List Nat) : Nat :=
  cd.chain.hash (bytes.map (· % 256)) % 2 ^ 256
```

and Lean core's own `Array`, `Except`, and `for` over a range.

**Whose trusted reading the change of `Lang.lean` enters**, by each
`Statements.lean`:

| Written with `Build`: the kernel language is read, so the new lines are | Read from ordinary functions: nothing of what changes is read |
|---|---|
| `examples/algebra` (1 file), `examples/babyjubjub` (1), `examples/calldata` (3), `examples/math` (6), `tests/control` (5), `tests/straight` (4) | `exp64`, `imt`, `merkle`, `mimc`, `poseidon`, `poseidon2`, `sphincs`, `starknet`, `tests/hash` |

The second column reads of `Lang.lean` only `Call`, `Chain`, how a
word of the data is read, `W`, `P`, `Outcome`, an error's bytes,
`maskFor` and `cutBytes`, and the change touches none of them.

### Two probes

**The reader's join.** `Scratch/Ends.lean` walks the elaborated terms
and counts, for a function and for each loop body, the `if`s, the
join points (`__do_jp`) and the ways through if what follows an `if`
is read once for each side:

| | `if`s | joins | ways |
|---|---|---|---|
| `verify`, outside loops | 9 | 8 | 512 |
| `commitAndOpenTrees`, outside loops | | | 16 |
| its loop over the inner layers: the body with the most `if`s | 4 | 3 | 10 |
| a Merkle layer's body | 4 | 3 | 6 |
| `indexToPointFast`'s body | 3 | 1 | 4 |
| `rebuildEvals` | | | 8 |
| `verifyTraceFromCalldata` | | | 6 |
| `entry` | 7 | 7 | |

- Why 30,600 ends last time: the reader has a choice only at a body's
  end and reads what follows an `if` once for each side, so ways
  multiply. And in `do`, `if c then throw e` followed by more code
  enters the join point from both sides, because the term is
  `bind (throw e) (fun _ => jp ())`: Lean does not know that a
  `throw` does not come back.
- What the reader has to do: read a `__do_jp` as `Prog.join`
  (`reader.md` has it designed), once; a side that ends in `throw`
  does not reach the join; a value assigned on a side is `ite` of the
  two, an array `aite`; a requirement on a side is asked under the
  side's condition; a loop or a call on a side is `ranIf`. The link
  of the function to its kernel is cut at each join, which the `do`
  term already names, so the proof is as long as the body and not as
  its ways.
- With it the longest body is read as 4 `if`s and 3 joins, not 10
  ways, and `verify` as 9 and 8, not 512.
- Not known: the lemma that ties `forIn` over a `Std.Range` to the
  kernel's `turns`, from Lean core alone, and what it costs to apply
  per loop.

**`Prog.comp`.** Timed alone on prefixes of the real program
(`checkOods`: 20,120 `let_` and 11 `req`), the time the kernel's
under `decide +kernel` by the profiler, the peak the watch's (imports
alone are 1.29 GB). Notes and files: `formal/probe/comp/README.txt`
of the held-out directory. No run was killed at 8 GB; six ended in 2 s
on a mistake of the probe (a false statement) and were run again.

| Items | `comp` | `ok` | `inOrder` | `checked` |
|---|---|---|---|---|
| 500 | 1.00 s, 1,530 MB | | | |
| 1,000 | 2.37 s, 1,791 MB | 0.22 s, 1,288 MB | | 2.95 s, 1,880 MB |
| 2,000 | 5.16 s, 2,348 MB | 0.45 s, 1,432 MB | 6.47 s, 2,395 MB | 7.02 s, 2,526 MB |
| 4,000 | 11.5 s, 3,519 MB | 0.92 s, 1,569 MB | 15.8 s, 3,608 MB | 17.2 s, 3,870 MB |
| 8,000 | 24.7 s, 5,931 MB | 1.94 s, 1,839 MB | 40.8 s, 6,111 MB | 44.3 s, 6,524 MB |

- **`Prog.comp` is linear**: the exponent is 1.16 over 500 to 8,000
  and 1.10 over the last doubling, and memory is 0.59 MB an item. The
  section above named it as the place that is not linear; that was
  wrong.
- **The term that is not linear is in `inOrder`**: `checked` less
  `comp` and `ok` is 1.4, 4.8 and 17.7 s, four times at each
  doubling. The lines are `Expr.lean:741`, `inOrder g (k + 1) ns`,
  together with `Expr.lean:639`, `ctx.put (d + 1) d ra.1`: each
  builds its own unevaluated `0 + 1 + ... + 1`, the same in shape and
  different in address, and when `inOrder` looks its counter up in
  the kernel's cache it meets `comp`'s and compares the two whole,
  `i` levels at node `i`. The evidence is by elimination: with
  `Nat.add k 1`, or the counter not read, or no `comp` before it, or
  a start at 1, the walk is linear (26.2, 26.1, 25.0 s at 8,000
  against 46.8), and a sample at 8,000 has half the time under the
  cache's `find` in `expr_eq_fn`. The kernel's source was not read.
- **What stops 20,000 bindings is memory before time.** By the line
  through 500 to 8,000, the whole program wants about 13 GB for
  `comp` and 14.5 GB for `checked` (extrapolated). The 690 s that did
  not finish was just under the 8 GB mark and is taken to have been
  the machine compressing memory; it was not run again.
- Of `comp`'s own cost, the trie of bindings (a `put` for each
  `let_`, a `get` for each `var`) is about 60% of the time and more
  than half the memory: with the binding not stored, 4,000 items take
  4.48 s and 2,332 MB. Appending in reverse gained nothing.
- Cut in pieces: eight checks of about 500 items in one file take
  8.1 s and 1,553 MB together, where 4,000 at once take 11.5 s and
  3,519 MB.

The repair, designed and not made:

1. `inOrder g (Nat.add k 1) ns`, one line; only `inOrder_at` is
   proved again, and it went through in scratch with the name
   changed. Measured: `inOrder` at 8,000 from 40.8 to 28.6 s. Not
   `Nat.succ`: a counter alone on it went from 1.05 s at 40,000 steps
   to 33 s at 80,000, twice. A rule for `kernel-check.md`: two
   counters that rise the same way inside one `decide` are compared
   whole against each other.
2. The memory: the check in pieces of about 500 items. The reader
   (untrusted) hands over a table from binding to node as a `Trie`; a
   new `compAt` compiles one piece with that table as its context and
   checks each `let_` against it in place of a `put`; one lemma says
   that if every piece holds, `Prog.comp` of the whole is the pieces'
   nodes appended, so `comp_ok` stays as it is. Estimated: 60 to 80
   lines of definitions, 200 to 350 of proof, 100 in `Read.lean` and
   `Gen.lean`; 20,000 items in about 25 s under 1.6 GB, inferred from
   the two experiments above, not built.
3. `Nat.mod`, `Nat.div` and `Nat.sub` written directly in `Trie.put`
   and `Trie.get`: 19% of `comp`'s time at 4,000. `Trie.get` is every
   artifact's lookup; not worth it before 2.

### The stages, corrected

**Stage 1's text, to be approved.** `Plain.lean` gains the five
definitions above. `Lang.lean` gains, with `old` read as today's
constructors and `loop`, `wloop`, `call`, `wcall` kept as the
special cases they are shown to be:

```lean
/-- A part of what a hash takes. -/
inductive Part where
  /-- `len` bytes of the word node `x` is, from its byte `start` on: the
      two are fixed, as in `hash` today. -/
  | word (x start len : Nat)
  /-- As many bytes of the call's data as node `len` says, from the offset
      node `off` is. -/
  | data (off len : Nat)
  /-- Of array `a`, as many entries as node `count` says from entry node
      `start` on, each as its last `width` bytes. -/
  | arr (a start count width : Nat)
  deriving DecidableEq, Repr

inductive Node where
  /-- Any node of today's language, meaning what it means today. -/
  | old (n : Adder.Node)
  /-- An array of as many entries as node `n` says, each the value of node `v`. -/
  | anew (n v : Nat)
  /-- An array of these constants. -/
  | alit (table : List Nat)
  /-- An array of the values of these nodes. -/
  | amk (xs : List Nat)
  /-- Array `a` with entry `i` set to `v`; `a` itself where `i` is past its end. -/
  | aset (a i v : Nat)
  /-- Array `a` with `v` after its last entry. -/
  | apush (a v : Nat)
  /-- Array `x` where `c` is not zero, `y` where it is. -/
  | aite (c x y : Nat)
  /-- Array parameter `j` of the body this list is. -/
  | avar (j : Nat)
  /-- Entry `i` of array `a`; 0 past its end. -/
  | aget (a i : Nat)
  /-- The number of entries of array `a`. -/
  | alen (a : Nat)
  /-- The hash of these parts, one's bytes after another's. -/
  | hashOf (parts : List Part)
  /-- Word `j` of the state a loop ends in, whose state is words and
      arrays: it starts from nodes `init` and arrays `ainit`. -/
  | loopW (b count : Nat) (init ainit : List Nat) (j : Nat)
  /-- Array `j` of that state. -/
  | loopA (b count : Nat) (init ainit : List Nat) (j : Nat)
  /-- Word `j` of what function `f` returns on words `args` and arrays `aargs`. -/
  | callW (f : Nat) (args aargs : List Nat) (j : Nat)
  /-- Array `j` of what it returns. -/
  | callA (f : Nat) (args aargs : List Nat) (j : Nat)
  deriving DecidableEq, Repr

/-- Words and arrays: a loop's state, a function's arguments, its results. -/
structure St where
  words : List Nat
  arrs : List (List Nat)

/-- How a loop or a call ends: with a state or results, or failing with
    the bytes the call then reverts with. -/
inductive Ended where
  | done (σ : St)
  | failed (data : List Nat)

structure Loops where
  turned : Nat → Nat → St → Ended
  called : Nat → St → Ended

/-- A body's parameters: words and arrays. -/
structure Env where
  word : Nat → Nat
  arr : Nat → List Nat

def partBytes (cd : Call) (vals : List Nat) (avals : List (List Nat)) : Part → List Nat
  | .word x start len => ((wordBytes (nth vals x)).drop start).take len
  | .data off len => bytesAt cd.data (nth vals off) (nth vals len)
  | .arr a start count width =>
    (((anth avals a).drop (nth vals start)).take (nth vals count)).flatMap fun e => (wordBytes e).drop (32 - width)

/-- The word and the array a node is, from those of the nodes before it:
    a node that is a word is the empty array, and one that is an array is
    the word 0. -/
def evalNode (μ : Nat) (cd : Call) (L : Loops) (env : Env) (vals : List Nat) (avals : List (List Nat)) : Node → Nat × List Nat
  | .old (.loop b count init j) => (nth (L.turned b (nth vals count) ⟨init.map (nth vals), []⟩).words j % μ, [])
  | .old (.wloop b count init j) => (nth (L.turned b (nth vals count) ⟨init.map (nth vals), []⟩).words j, [])
  | .old (.call f args j) => (nth (L.called f ⟨args.map (nth vals), []⟩).words j % μ, [])
  | .old (.wcall f args j) => (nth (L.called f ⟨args.map (nth vals), []⟩).words j, [])
  | .old n => (Adder.evalNode μ cd Adder.noLoops env.word vals n, [])
  | .anew n v => (0, List.replicate (nth vals n) (nth vals v))
  | .alit table => (0, table)
  | .amk xs => (0, xs.map (nth vals))
  | .aset a i v => (0, setAt (anth avals a) (nth vals i) (nth vals v))
  | .apush a v => (0, anth avals a ++ [nth vals v])
  | .aite c x y => (0, if nth vals c = 0 then anth avals y else anth avals x)
  | .avar j => (0, env.arr j)
  | .aget a i => (nth (anth avals a) (nth vals i), [])
  | .alen a => ((anth avals a).length % W, [])
  | .hashOf parts => (cd.chain.hash (parts.flatMap (partBytes cd vals avals)) % W, [])
  | .loopW b count init ainit j => (nth (L.turned b (nth vals count) (stOf vals avals init ainit)).words j, [])
  | .loopA b count init ainit j => (0, anth (L.turned b (nth vals count) (stOf vals avals init ainit)).arrs j)
  | .callW f args aargs j => (nth (L.called f (stOf vals avals args aargs)).words j, [])
  | .callA f args aargs j => (0, anth (L.called f (stOf vals avals args aargs)).arrs j)

/-- What a kernel or a body asks, in the order it asks. -/
inductive Req where
  /-- Node `r` is not zero: else the call reverts with `data` and then
      the words of nodes `args`, 32 bytes each. -/
  | nonzero (r : Nat) (data : List Nat) (args : List Nat)
  /-- The loop or the call node `r` names did not fail: else the call
      reverts with what that failed with. -/
  | ran (r : Nat)
  /-- The same, asked only where node `c` is not zero. -/
  | ranIf (c r : Nat)
  deriving DecidableEq, Repr

/-- The bytes of the first requirement that fails. -/
def firstFailure (L : Loops) (g : List Node) (vals : List Nat) (avals : List (List Nat)) : List Req → Option (List Nat)
  | [] => none
  | .nonzero r data args :: reqs =>
    if nth vals r = 0 then some (data ++ args.flatMap fun a => wordBytes (nth vals a)) else firstFailure L g vals avals reqs
  | .ran r :: reqs =>
    match (nodeAt g r).bind (failureAt L vals avals) with
    | some d => some d
    | none => firstFailure L g vals avals reqs
  | .ranIf c r :: reqs =>
    if nth vals c = 0 then firstFailure L g vals avals reqs else
    match (nodeAt g r).bind (failureAt L vals avals) with
    | some d => some d
    | none => firstFailure L g vals avals reqs

/-- A body: its nodes; the nodes that are the next words and the next
    arrays of a loop's state, or a function's results; what it asks; and,
    for a loop, the node that says this turn is the last. -/
structure Body where
  nodes : List Node
  next : List Nat
  anext : List Nat
  requires : List Req
  stop : Option Nat

/-- What a turn does. -/
inductive Step where
  | go (σ : St)
  | stop (σ : St)
  | fail (data : List Nat)

/-- One turn: it fails where a requirement of the body does; else the
    next state is what the body's `next` and `anext` name, and the loop
    stops there where the body's `stop` is not zero. -/
def turn (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (r : Nat) (σ : St) : Step :=
  let v := eval μ cd inner (loopEnv B.next.length σ r) B.nodes
  match firstFailure inner B.nodes v.1 v.2 B.requires with
  | some d => .fail d
  | none =>
    let σ' : St := ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩
    match B.stop with
    | none => .go σ'
    | some s => if nth v.1 s = 0 then .go σ' else .stop σ'

/-- At most `r` turns, counting down. -/
def turns (μ : Nat) (cd : Call) (inner : Loops) (B : Body) : Nat → St → Ended
  | 0, σ => .done σ
  | r + 1, σ =>
    match turn μ cd inner B (r + 1) σ with
    | .go σ' => turns μ cd inner B r σ'
    | .stop σ' => .done σ'
    | .fail d => .failed d

/-- A call: it fails where a requirement of the body does, else returns
    what the body's `next` and `anext` name. -/
def applied (μ : Nat) (cd : Call) (inner : Loops) (B : Body) (args : St) : Ended :=
  let v := eval μ cd inner (callEnv args) B.nodes
  match firstFailure inner B.nodes v.1 v.2 B.requires with
  | some d => .failed d
  | none => .done ⟨B.next.map (nth v.1), B.anext.map (anth v.2)⟩

/-- What a kernel does: it reverts with the bytes of its first requirement
    that fails, and returns the words of nodes `outs` if none does. -/
def outcomeOf (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (outs : List Nat) (reqs : List Req) : Outcome :=
  let v := eval μ cd L env g
  match firstFailure L g v.1 v.2 reqs with
  | some d => .reverts d
  | none => .returns (outs.map (nth v.1))
```

`anth`, `setAt`, `nodeAt`, `bodyAt`, `Ended.words`, `.arrs`,
`.failure`, `noEnv`, `noLoops`, `loopEnv`, `callEnv`, `stOf`,
`loopsBelow`, `loopsOf` and `Compiled` are in the scratch file as
they would go in: lookups in a list and the same recursion over
bodies as today, with `Ended` where there was a list. About 200 lines
of `Lang.lean` are added or changed, where 150 to 250 was estimated.

**Stage 1 cut in three.**

| | What goes in | The artifacts | Shown at its end | Lines, estimated |
|---|---|---|---|---|
| 1a | The text above, once, in `Lang.lean` and `Plain.lean`. Today's definitions move to a file of the proof that nobody reads, and one theorem (the scratch `outcome_old`, restated for a kernel with no new node) carries every final theorem from the old statement to the new. `Check.lean`, the optimizer and `Gen` do not change | byte for byte, and no proof file is regenerated beyond the last line of each | the four kernels under `tests/`, their values by `decide`; every `Statements.lean` on the new meaning | 400 to 700 |
| 1b | The checker's soundness, `Loop`, `Call` and `Refine` proved on the new meaning directly, for the nodes there are today; the bridge and the old definitions deleted. Nothing new is accepted | byte for byte | nothing new: this is the commit with the least to show | 800 to 1,300 |
| 1c | The reader of `do`: `for` with `break`, joins, `throw`. The code: a failure as a flag tested after the loop, an `if` as a mask | new ones | `rpow`, held-out A's `_verify` (its three losing rows still lose), `drawFelt` | 1,000 to 1,800, and the optimizer's 300 to 600 |

1a is where the trusted files change and is small enough to read in a
sitting; if the meaning is wrong, it is found there or in 1c, before
arrays are built on it. The risk 1a carries alone: a meaning for
arrays that nothing compiles until stage 3, tested only by evaluation.

**The fact between two values, pulled forward.** `x + c ≤ y` for
nodes `x`, `y` and a constant `c` depends only on arrays existing, so
it moves from stage 4 into stage 3, and stage 4 keeps the jump and
the values kept in memory. A second user, as the rule needs: `pick`
without its mask. Held by hand against the loops that decide it:

- a Merkle layer: `out ≤ i`, `i < len`, `len ≤ size`, and
  `i + 1 < len` on the side with a pair: all of the form, so no
  access is checked and the turn is the 338 or 399 measured, against
  437;
- the insertion sort `j ≤ i`, `unique` `u ≤ i`: of the form;
- **not of the form**: `rebuildEvals` writes at
  `s * subsetSize + off`, a product. Those writes are checked;
  estimated under 1% of a call.

| | Stage | Built | Compared with |
|---|---|---|---|
| 1a | the meaning, once | the bridge theorem; four kernels by `decide` | every artifact, byte for byte |
| 1b | the proofs on it | nothing new | the same |
| 1c | the reader of `do`; flag and mask | `rpow`, `_verify`, `drawFelt` | Solady, the incremental tree, the channel's draw |
| 2 | a failure where it happens | `_verify`'s three rows, `mulDiv` | A's losing rows, `FullMath` |
| 3 | arrays as regions, and the fact `x + c ≤ y` | the queries sorted and unique, `batchInv`, `processMultiProof`, a Merkle layer with a mask | `_sampleQueryPositions`, the batch inverses, OpenZeppelin, `verifyTraceFromCalldata` at 399 against 437 |
| 4 | a jump for an `if` that does work; values kept in memory | the Merkle layer with jumps, `computeSwapStep` | 338 against 437; `SwapMath` |
| 5 | nothing new: the quotients, FRI | `answers`, `friLayer` | the stretches |
| 6 | the reader's scale, a file a function | `verify`, whole | 1,364,723 to 3,261,271 |

The lines of stages 2 to 6 are as estimated before; the total stays
6,000 to 10,500 counted and twice that doubled. None of it is
designed to its proofs.

**The gas expected, stretch by stretch**, on the second fixture
(1,364,723; the stretches from `evmrun stretches`, the functions from
`tools/prof`):

| Stretch | Baseline | Expected | From |
|---|---|---|---|
| entry and decoding | 17,218 | even | estimated: copies and bounds, no arithmetic |
| the constraint's check | 20,980 | wins, 10 to 30% | estimated from arithmetic measured elsewhere (`hash2` called directly 36,000 against 40,420; the Poseidon examples) |
| setup | 1,884 | even | estimated |
| commitments, channel, nonce, queries | 110,573 | even | estimated: Keccak's own price is most of it; the sort (24,320) is not measured |
| the trace's Merkle paths | 316,649 | wins 9% of the turns with a mask, 22% with jumps; **loses 8% if the six accesses are checked** | measured by hand: 399 and 338 against 437, 470 by the prices |
| the quotients | 262,700 | even, perhaps 10% either way | **not measured**. Residues against the Yul's packed words: the one such loop measured, the last layer's sum, loses (186 against 135) |
| FRI: the last layer's polynomial | 322,672 | even | measured by hand: 16,994 against 16,983 a point |
| FRI: its Merkle layers, the folds, `rebuildEvals` | 312,047 | the Merkle turns as the trace's (measured by hand); the rest even; `rebuildEvals`' checked writes lose under 1% of the call | the split of this stretch between Merkle turns and the rest was not taken; the rest is estimated |

- Together, estimated: 3 to 8% under the baseline if the fact holds
  in the Merkle loops, and level or a little over if it does not.
  The Merkle turn is the one place with a measured gain, and it is
  28% of the call.
- Where it loses for certain today: a pair with a mask (399 against
  359), a coefficient of the last layer's sum (186 against 135).
- The hand figures are turns written as the optimizer could at best
  emit them, not what it emits. Nothing of the verifier has been
  compiled.

### What is not known

- Three errors no input reached, and the paths listed with them.
- That no read is out of range and no checked operation panics for
  an accepted configuration: read site by site, not proved. The
  theorem would be about the Lean function, whose reads out of range
  are 0, so a mistake here is a difference from the Solidity the
  theorem does not see.
- The `forIn` lemma and its cost.
- Whether the reader can make `Array QM31` four arrays without the
  source saying so.
- The quotients' gas.

## `Lang.lean` left as it is, and the source's arithmetic, 2026-12-09

Items 1 to 4 of the round before were accepted, and the source's shape
stays. Of the trusted text only `Plain.lean`'s five definitions were
approved; they are in (`9827030`). `Lang.lean`'s change was held back
for the question this section answers first. Scratch is under
`.context/heldout/stwo/verify/` as before (`Scratch/Two.lean`,
`natarith/`, `unit/README2.txt`). No watched run was killed.

### The way that does not change `Lang.lean`

**It works, and then the trusted change is `Plain.lean`'s seven lines
and nothing else.** The new meaning goes in a new file of the library
that nobody reads (call it `Kernel.lean`), the checker's soundness is
proved over it, and a statement in today's words is got through a
bridge that stays.

Who names what of `Lang.lean` today, and what becomes of it:

| File | What it names | In this way |
|---|---|---|
| `Check.lean` | `Node` (`Ctx.graph : Trie Node`), `Loops`, `Op.eval` | its graph holds the new file's nodes; `Op` stays `Lang.lean`'s |
| `Sound.lean`, `Frame.lean` | `eval`, `outcomeOf`, `Loops`, `Env` (`seg_sound`, `last_sound`) | restated over the new file's |
| `Loop.lean` | `turn`, `turns` (`loop_sound`) | the same |
| `Call.lean` | `applied`, `loopsBelow`, `loopsOf`, `evalNode`, `evalFrom` (`call_to`) | the same |
| `Refine.lean` | `outcomeOf`, `loopsOf`, `Body` (`refine_outcome`, `refine_outs`) | the same |
| `Expr.lean`, `Read.lean` | `Prog.comp` writes `Node`s; `comp_ok` over `outcomeOf`, `turns`, `applied`; `f.kernel : K` | the reader of today is not touched; the reader of `do` writes the new file's nodes |
| `Build.lean` | `compile : K → Compiled`, `outcome`, `denote` | not touched: a `Build` kernel is an `Adder.Compiled` as now |
| `Gen.lean` | writes `Node`, `Body` literals, `loopsOf`, `Compiled` | writes the new file's literals, and one more line an artifact: the bridge |

None of these is trusted, and none names a thing that could not be
named in another file. What the new file itself takes from
`Lang.lean`, which stays where it is and is read as now: `Op` and
`Op.eval`, `Call`, `Chain`, `nth`, `wordBytes`, `bytesAt`,
`cutBytes`, `Outcome`, `W`, `P`, `maskFor`.

- Every kernel there is today, written with `Build` or read by
  today's reader, stays an `Adder.Compiled`. Its artifact proves the
  code against `up k` in the new meaning and ends with
  `outcome_old`, so `SpongeArtifact.returns` and its like keep their
  statements, and all 20 theorems of `Build` kernels and every
  `Statements.lean` keep their text.
- A function read by the reader of `do` has a kernel of the new file
  and a theorem about the function: `Runs cd code (.of (f cd …))`.
  It reads the function, `Plain.lean`, `Evm.lean` and of `Lang.lean`
  what a read function reads today. The pin
  `(compile f.kernel).modulus = P` is not needed for it: the function
  says its modulus in each `Mod.` operation and the reader passes
  that one on (`Read.lean:996`).
- What it costs: two meanings in the library for good, `Lang.lean`'s
  for the kernels people read and the new one under every proof; the
  bridge (123 lines in scratch) kept; `up` over each source kernel's
  nodes in `src_ok`, one constructor a node more for the kernel to
  walk if the new `Node` wraps the old, nothing if it is an inductive
  of its own with `up` a function.
- **Not checked**: what `src_ok` costs with `up` in it, and that
  `Gen`'s statements still match syntactically (`kernel-check.md`)
  once the bridge's line is in them. Both are stage 1b's.

**A `Build` kernel that wants an array or a loop that fails** cannot
have one: `Build` writes `Adder.Node`. Either the function is written
as an ordinary function, which is what the tool is for, or a second
builder over the new file is added, and that example's
`Statements.lean` then says that the new file is read: the new
meaning becomes trusted for that example and no other. Nothing asks
for it now.

**1a and 1b again, this way.**

| | What goes in | The artifacts | Shown at its end | Trusted | Lines, estimated |
|---|---|---|---|---|---|
| 1a | `Kernel.lean`: the meaning (scratch `Next.lean`, with a loop and a call as one constructor each, below) and `Bridge.lean`: `up`, `outcome_old`. Nothing else changes; nothing uses them | not regenerated, not a byte | four kernels under `tests/`, their outcomes by `decide` against the functions | nothing | 500 to 800: 300, 130, and the kernels |
| 1b | the checker and its soundness, `Loop`, `Call`, `Refine` over the new meaning, for the nodes there are today; `Gen` writes the new literals and the bridge's line | the code byte for byte; the generated Lean files are regenerated and differ | every final theorem, unchanged in its text | nothing | 900 to 1,500: the 800 to 1,300 of before and `Gen`'s 100 to 200 |

1a was 400 to 700 with the trusted change in it and is now a commit
that cannot break anything. 1b is the same work as before and does
not delete the bridge. The trusted files changed once, on 2026-12-09,
by seven lines.

### Two places in the new meaning

**A failure seen only where it is asked.** A loop or a call that
fails is the word 0 and the empty array, and without `ran` the kernel
goes on.

- What the reader's link already stops: a kernel read from a function
  comes with a proof that the function is the kernel's meaning on
  every call. A kernel that does not ask is not the function where
  the loop fails, and the proof does not go through. In the way
  above nobody reads a kernel of the new language, so for trust the
  link is all that is needed and it is complete.
- What a check adds: a refusal that names the node, before a proof
  fails without saying why; and something for a kernel a person
  would read, if `Build` ever writes one. It cannot judge the
  condition of a `ranIf`, so it is not a guarantee of the meaning.
- The check, tried (`Scratch/Two.lean`): the first writing, every
  node that names a loop or a call is asked about, **refused two of
  the four hand kernels**, for two reasons that are both right: the
  sort's loops have bodies that cannot fail, and the Merkle layer's
  loop is named by four nodes, one for each output, of which one was
  asked. The second writing asks only of a body that can fail (it has
  a requirement, or runs one that can: computed over the bodies in
  order) and once for each run (the same body, count and start):
  `Compiled.asksAll`, 45 lines. It accepts the four and refuses the
  layer's kernel without its `ran` and `rpow`'s without its own.
- Another shape, not taken: a requirement as a node, the order of
  failures the nodes' order, and a loop's condition in the node. Then
  a kernel that does not ask cannot be written. It changes
  `outcomeOf`'s shape for every kernel there is, which the checker's
  facts follow today, and the bridge would have to show that a list
  of requirements after the nodes is some order of nodes. Not costed.
- Proposed: `asksAll` as a check `Gen` runs and the reader's link
  assumes nothing of; no hypothesis of any theorem.

**Eight constructors.** They need not be eight. Scratch kept
`Lang.lean`'s four under `old` and added four; with what a node is of
a run named apart,

```lean
inductive Out where
  | res (j : Nat)    -- word j, as a residue of the modulus
  | word (j : Nat)
  | arr (j : Nat)
-- loop (b count : Nat) (init ainit : List Nat) (out : Out)
-- call (f : Nat) (args aargs : List Nat) (out : Out)
```

each of the eight is one of these two by `rfl` (`Scratch/Two.lean`,
eight examples): `loop b c i j` is `loop b c i [] (.res j)`, `wloop`
the same with `.word j`. In a file of its own the new `Node` has the
two, and `up` sends the old four to them. Had `Lang.lean` been
changed, the old four as abbreviations would have broken every
`match` on them in the checker; that reason is gone with the file
left alone. It also makes "the same run" of the check above a
comparison of four fields.

### The source's `Nat` arithmetic

The stage table did not have it. `verify` is written over `Nat`:
field arithmetic through `Mod.` operations and words through
`Plain.lean`'s, but sizes, indices, offsets and counters with Lean's
`+`, `*`, `-`. Counted twice, by reading and by a program over the
elaborated terms (`natarith/Count.lean`, 1.56 s, 1.3 GB), which agree
function by function; the classes are by reading, and nothing is
proved.

| | `+` | `*` | `-` | `/` | `%` | `^` | `<` and its like |
|---|---|---|---|---|---|---|---|
| Field | 0 | 1 | 5 | 0 | 0 | 0 | 4 |
| Channel | 3 | 1 | 1 | 0 | 11 | 4 | 2 |
| Domain | 2 | 2 | 2 | 0 | 0 | 0 | 2 |
| Merkle | 16 | 9 | 0 | 0 | 0 | 0 | 3 |
| Fold | 55 | 31 | 4 | 1 | 0 | 0 | 1 |
| Fri | 14 | 5 | 4 | 0 | 0 | 0 | 5 |
| Pcs | 19 | 4 | 19 | 0 | 0 | 0 | 16 |
| Verify, a call's code | 17 | 0 | 1 | 0 | 0 | 5 | 13 |
| all (`Config.valid`, a proposition, apart: 2, 1, 0) | 126 | 53 | 36 | 1 | 11 | 9 | 46 |

No shift or mask on `Nat` by Lean's own operators, no `Nat.add` by
name. Beside these the terms hold 126 `a[i]!`, 61 `set!`, 37
`replicate`, 1 `push`, 63 ranges.

**Where the bound comes from** that makes `+` an ADD and `*` a MUL
(the result under 2^256), for a call `entry` accepts under
`Config.valid`:

| Source of the bound | `+` | `*` | `-` (that it does not pass zero) |
|---|---|---|---|
| a mask, a shift, a `%` or a literal at the spot | 14 | 1 | 18 |
| the call's data: a length checked, a 16-bit count read | 7 | 7 | 0 |
| the configuration | 4 | 0 | 5 |
| a loop's invariant of the form `x + c ≤ y` | 79 | 29 | 9 |
| a loop's invariant not of that form | 22 | 16 | 3 |
| none | 0 | 0 | 1 |

A site of a function called from several places is put with the
caller that tells it least.

**Not of the form `x + c ≤ y`**, 38 sites of `+` and `*`:

- a product of two values of the run, 26: `Fold.lean:138` to 153 and
  168 to 184 (the two general folds), `Fri.lean:51`, 54, 67, 80
  (`rebuildEvals`). For the result's size alone two bounds by a
  constant multiply (at most 255 subsets, a stride of at most 2^29);
  for an index under an array's size it takes
  `s * h + i < n * h = size`;
- a coefficient that is not 1, 3: `Pcs.lean:194`
  (`cursor + 26 * (nInner - i) ≤ B`), `Pcs.lean:220` (16 for 26),
  `Verify.lean:107` (17 turns, gone if unrolled). Two loops with no
  site of their own need the same kind (`Pcs.lean:232`,
  `Fri.lean:123`), and 15 sites counted in the form lean on them;
- a power of the counter, 2: `Fold.lean:208`, 209 (`evalLinePoly`),
  `step * 2^(logN - k) ≤ n`;
- a bound on an array's entry, 7: `Pcs.lean:142` to 147
  (`trees[t].nCols`, `ppQueryToRow[q]`, `treeRowsCdOffset[t]`); gone
  if `trees` is `verify`'s literal and `t` unrolled.

Four more hold by bits and not by size (`Fri.lean:66`, 71,
`Pcs.lean:42`, 45: a word shifted left has its low bits 0).

**But a bound on the size of a result does not need the relation.**
For `+` to be ADD only `a + b < 2^256` is asked, and that follows
from a number above each operand: a count of 16 bits, a size under
2^29, a counter under its loop's count. Every one of the 38, taken
for its size alone, has such numbers (read, not proved). The
relation between two values is needed for two other things: that an
index is under an array's size, which is gas and not meaning, and
that a subtraction does not pass zero.

**Subtraction**, 36 sites. `Nat`'s stops at 0 and SUB wraps.

- 32 do not pass zero: a guard just before, a mask, the configuration
  or a counter (18, 5, 9).
- 3 need more than the form: two in `Fri.lean`, of which line 100
  wants an implication between two fields of a structure, and
  `Pcs.lean:57` (`i = 0 ∨ 1 ≤ u`).
- **1 does pass zero in an accepted call**: `Domain.lean:49`,
  `win := win - 1` in `indexToPointFast`, on the eighth turn when the
  index's last four bits are not 0. `Nat` gives 0, SUB 2^256 - 1, and
  they are the same only because the value is not read again.
- 6 sit behind `∨` or `∧` (`Pcs.lean:48`, 54, 80, 87, 92, 214:
  `i = 0 ∨ … mapped[i - 1]!`). In Lean `i - 1` at 0 is 0 and the read
  is of entry 0, whichever side is evaluated.
- 8 are where the Solidity panics on checked arithmetic and the Lean
  goes on with 0 (`Domain.lean:99`, `Fold.lean:186`, `Fri.lean:100`,
  128, 140, `Pcs.lean:64`, 175, 176), out of reach under
  `Config.valid` by reading. At `Pcs.lean:176` the Lean reverts a
  little later with `InvalidFriConfig`: other bytes than the panic's.

How they become the same without a fact: the reader writes `a - b`
as the subtraction that stops at 0 (SUB times `a ≥ b`, about 15 gas),
which is Lean's meaning on every input, the 6 and the 1 included.
The fact `b ≤ a`, where the optimizer finds it and the checker
accepts it, takes the guard off. So no subtraction is refused, and
what a missing fact costs is gas.

**Who sets a bound, and when.**

| What | Who | Stage |
|---|---|---|
| a number above each value: from a literal, a mask, a shift, `%`, a word of the data, a requirement `x < k` before it, a sum and a product of such, a `for`'s counter under its count, a sum grown by a constant a turn | the reader, in the kernel it writes and in the proof that the function is that kernel (an interval a binding, proved once in `comp_ok`'s like) | 1c |
| the same for an array's size and its entries (every entry under one number) | the reader | 3 |
| `x + c ≤ y` between two values | the optimizer's certificate, the checker's rule | 3 |
| `-` that stops at 0, `%` by what may be 0 | the reader writes the guarded form; the fact takes it off | 1c, 3 |
| a product for an index (`rebuildEvals`, the general folds) | nobody: the access is checked by the code | |

**A `+` or a `*` with no number above it is refused**, with the
line: the reader cannot write a word for a number that may not be
one. The source then says the requirement it relies on at the spot
(`if n ≥ 2^16 then throw …`), which is also what the Solidity's
types say for it. The reader adds no requirement of its own: the
function is what the theorem is about. For `verify` this means
`Config`'s fields bounded by `Config.valid` asked in `entry`, or the
configuration read as bytes; and the arguments of `verify`, the
entries of its arrays and `nDraws` as words.

Lines, estimated and not designed to their proofs: the reader's
numbers above values 400 to 800 in stage 1c (1,000 to 1,800 becomes
1,400 to 2,600), arrays' sizes and entries 150 to 300 in stage 3.
The whole is then 6,700 to 11,800 counted, 13,400 to 23,600 doubled.

| | Stage | Built | Trusted |
|---|---|---|---|
| 0 | `Plain.lean`'s five definitions | done, `9827030` | 7 lines, the only ones |
| 1a | `Kernel.lean`, `Bridge.lean` | four kernels by `decide` | none |
| 1b | the proofs over the new meaning, the bridge kept | every artifact's code byte for byte | none |
| 1c | the reader of `do`, **with a number above each value**, `-` that stops at 0; flag and mask | `rpow`, `_verify`, `drawFelt`: built on 2026-12-09, below | none |
| 2 | a failure where it happens | `_verify`'s three rows, `mulDiv` | none |
| 3 | arrays as regions, **their sizes and entries bounded**, the fact `x + c ≤ y` | the queries, `batchInv`, `processMultiProof`, a Merkle layer with a mask | none |
| 4 | a jump for an `if` that does work; values kept in memory | the Merkle layer with jumps, `computeSwapStep` | none |
| 5 | the quotients, FRI | `answers`, `friLayer` | none |
| 6 | the reader's scale | `verify`, whole | none |

### The paths not reached, and reads out of range

`Plain.lean` first: the five definitions are in, `make check` passed
under the watch (1,245 s; the largest process 2,983 MB, the build's
processes together 15.7 GB at the most), and it left no file changed
but `Plain.lean`: no artifact moved by a byte.

Function by function against the Solidity through a forge harness
(`unit/run2.zsh 40`, `unit/README2.txt`): 12,690 cases in 308
comparisons, return data and revert bytes. The private functions are
reached through copies of the source with `private` made `internal`,
kept under the held-out directory.

| What | Cases | |
|---|---|---|
| `sampleQueryPositions`, log sizes 0 to 6, up to 100 queries: 290 of 385 with repeats, 6,406 positions dropped | 385 | same |
| the same at log sizes 8, 10, 12 (56 of 120 with repeats), 20 to 255, no query | 269 | same |
| each drawn word as a case | 2,156 | same |
| the same with a log size of 256 or more | 6 | **differ**: the Solidity panics on a checked subtraction, the Lean's mask is 0 and it returns position 0. The constructor holds the log size to 30 |
| the draw on the two states found where it tries again, and beside them | 12 | same |
| `drawSecureFelt` on random states | 100 | same |
| `verifyDecommit` on proofs that pass every check: steps 1 to 5, mixed steps a layer, leaves not packed, a last tree of height 0 | 320 | same, all return |
| `verifyDecommit` on those broken in 17 ways | 3,351 | same, the bytes equal |
| the values layer by layer: subsets, indices, queries, folds, the cursor | 5,033 | same |
| `rebuildEvals` alone | 962 | same |
| `canonicCosetVanishing` at a point of the domain | 96 | same, all 0 |

- **The draw's second try** needs a limb of the hash at or above
  `0xfffffffe`: 3.7e-9 a hash. A search in forge over 2^30 hashes
  found two states, one with a limb `0xffffffff` and one with the
  bound itself; on both, each side hashes twice and ends at the same
  elements. Two refusals in a row were not reached.
- **The proofs for the other steps are made without a prover**
  (`Unit2.lean`): random values, random siblings with the root they
  give taken as the commitment, the port's own fold for the next
  layer, a last polynomial through the last values. They prove
  nothing and pass every check of `verifyDecommit`. Since the next
  layer comes from the port's fold, agreement on the proofs that
  pass is of the Solidity's folds with the Lean's, which is what was
  asked; the values layer by layer come from a hand copy of
  `verifyDecommit`'s first two steps in the harness, and the source's
  own function is compared by its outcome.
- `FriLastLayerEvalMismatch`: reached through `verifyDecommit`, 770
  cases, same.
- `FriInvalidNumLayers`: reached through `rebuildEvals` (35) and
  `verifyDecommit` with a packed layer of step 1 (40), same. By
  reading, `verify` cannot raise it.
- **`ZeroVanishingEval`: not reached and not run.** `verify` raises it
  when the point drawn from the hash is one of the trace's domain:
  2^logSize values among about 2^124. No argument sets it and a
  prover could not either. The 96 zeros above are what stands for it.

**Reads and writes out of range, counted.** A copy of the verifier
with each `a[i]!` and `set!` going through a function that counts
(`Counted/`, made by a script from `WideFib/`; 126 reads and 61
writes, 187 sites; no `getD` or `a[i]?` in the port):

| Inputs | Sites run | Reads and writes | Out of range |
|---|---|---|---|
| the four fixtures and the 232 broken calls | 121 | 1,005,147 | 0 |
| the first harness's 11,798 cases | 139 | 410,247 | 3 |
| the second's 12,690 | 136 | 5,904,186 | 0 |

- The 3 are one site, `Fold.lean:203`, `basis.set! 0 1` in
  `evalLinePoly` given no coefficient; `verify` refuses a last
  polynomial of length 0 before it.
- Every one of the 187 sites ran in some input, 121 of them in whole
  calls. The copy's outcomes are those of the port on all of them.
- A count over inputs, not a proof of a bound.

Still not compared as functions: `commitAndOpenTrees` and
`verifySinglePointValues` (only inside whole calls), a retry inside
a whole `verify`, gas.

### What is not known

- That each of the 38 sites has a number above it, and that 32
  subtractions do not pass zero: by reading.
- What the interval costs in the reader's proof, and whether a sum
  grown by a constant a turn can be had without a lemma a loop.
- `src_ok` with `up` in it.

## Stages 1a and 1b: the checker proved over a language beside `Lang.lean`, 2026-12-09

`Lang.lean` is left as it is. The meaning with arrays, loops that stop
or fail and functions that fail is in `formal/Adder/Kernel.lean`, not
trusted; the checker and its soundness are proved over it; and every
final theorem is stated as it was. No source was added and no code
changed by a byte. What the checker's files became is in `layers.md`,
a generated file's new head and last line in `kernel-check.md`. No
watched run was killed.

**Memory.** The group of processes is now held to 12 GB as well as one
process to 8 GB (the watch kills on either). `lake` has no option for
its jobs; `LEAN_NUM_THREADS=3` in the environment of my runs lowers
them. The same clean build of `tests/control`: 13 s with one process at
1,802 MB and the group at 15,185 MB by default, 24 s with 1,821 MB and
4,120 MB with it. A clean `make check` with it takes 1,328 s where the
default took 1,245 s (that one after `Plain.lean` changed, so nearly
clean), and its group peaks at 5.1 GB for 15.7 GB.

**1a** (`c43249a`). `Kernel.lean` 389 lines, `Bridge.lean` 168,
`tests/meaning` 392 and its Makefile 14: 963 for 500 to 800 estimated.
The test is what was under-counted: the four functions and their
kernels are 392 lines.

- `Kernel.lean`: scratch's `Next.lean` with a loop and a call as one
  constructor each and what is taken of them apart (`Out`: a word as a
  residue, a word, an array), and `Compiled.asksAll`.
- `Bridge.lean`: `up : Adder.Compiled → Kernel.Compiled` node by node
  (`upNode`, a function over `Lang.lean`'s 22 constructors, no wrapper),
  `outcome_old` and `den_old` about it, axioms `propext` and
  `Quot.sound`. It built the first time from the scratch proof.
- `tests/meaning`: `rpow`, `_verify`, the sort with `unique` and the
  Merkle layer, each as a function and as a hand kernel; every sample
  (12, 10, 9, 9 calls) by `decide +kernel`; `asksAll` takes the four
  and refuses the three whose loops can fail once their `ran` is
  taken out. Its build is 47 s and 5.2 GB in one process, which is
  the kernel evaluating the functions' `for` loops: the dearest file
  of `make rules` for what it shows, and the first to cut if it is in
  the way.
- Both files say at their head that they are not trusted and that no
  final theorem is stated with their definitions.

**The probe before 1b**, on a straight-line artifact of 1,761 source
nodes (`mimc`) and on the largest proof file (`imt`, a body of 2,189),
`lean -Dprofiler=true` under the watch:

| | as it was | with `up` in it |
|---|---|---|
| `mimc`, the source's nodes against their trie | 5.99 s, 2,293 MB | 6.30 s, 2,367 MB |
| `imt`, the source's two bodies | 2.75 s, 1,953 MB | 2.99 s, 2,033 MB |
| the last step, rewriting with the bridge | | 7 ms in each |

5 and 9% on the one check that changes, which is a few seconds of a
file of one to two minutes: far under the 1.5 times at which the round
was to stop. The statements match syntactically once the source is
written `(compile k).nodes.map upNode` everywhere.

**1b**, in three commits. It could not be cut finer with each passing
`make check`: an artifact is stated against the library, so the
checker's files, `Gen` and the generated files move together or the
checker is kept twice.

| Commit | What | `make check`, `LEAN_NUM_THREADS=3` |
|---|---|---|
| `a3b6058` | `KernelProps.lean` (463 lines): `den_add` and its like, loops and functions over words alone, the trie's lemmas; two statements for `Gen` in `Bridge.lean`. Nothing uses them | 468 s, 2,744 MB one process, 2,807 MB the group (little to rebuild) |
| `3bab40d` | `Check`, `Sound`, `Loop`, `Frame`, `Call`, `Dispatch`, `Refine` in `namespace Adder.Kernel` (209 lines added, 196 removed); `Gen.lean` (90, 54); the 67 generated proof files | clean: 1,361 s, 4,944 MB, 5,300 MB. Before it, clean: 1,328 s, 4,989 MB, 5,078 MB |
| this one | the record | none: documentation |

The seven files were estimated at 800 to 1,300 lines and took 405
changed. The estimate supposed the proofs unfolded `evalNode`; they
rest on `den_add` and its like and on `loopsBelow_at`, which
`KernelProps.lean` states again with the same hypotheses, so `Check`,
`Loop`, `Frame` and nearly all of `Sound` went through on a namespace
and seven renamings. What took proof: three lemmas about two
environments that agree (an environment now has arrays, read by
`avar`), the four about an outcome (a list of requirements is no
longer a recursion over pairs: `outcomeOf_nil`, `outcomeOf_cons`), and
`Refine`'s relation between bodies, restated for plain bodies. The
reader's files (`Expr`, `Read`, `ReadTest`, `Build`, `Export`,
`PlainProps`) were not edited.

**The conditions at the end**, and what showed each:

| Condition | Shown by |
|---|---|
| every `Statements.lean` as it was | `git diff a3b6058 3bab40d --stat -- '*Statements.lean'`: empty |
| every code, fact, plan and gas file the same | `git status` after the regeneration and after `make check`: no path under an `artifacts/`; only `proofs` targets were run, never `regen` |
| every final theorem the same term | a generated file's last statement differs only by `Adder.` before `den`, `loopsOf`, `noEnv`, `outcomeOf`, which its `open` now hides; each `Statements.lean` builds against it unedited, with its `#print axioms` pins |
| every tamper refused | `make check` runs each directory's `tamper` and passed; the 95 tamper files written by the new `Gen` are the old ones' lines but for the `open` |
| no check weaker | the diff of the checks is the patterns for a loop and a call (two more arguments, so fewer nodes match, not more) and the environment of a call's span; no conjunct was removed. `Check.lean`'s own diff is its namespace, an import, a coercion and one name |
| `asksAll` run | in `Gen`, on `up (compile k)`, before anything is written; no kernel there is fails it, so its refusal is exercised only in `tests/meaning` |

Times of writing the proof files again (`make proofs`, a directory): 2
to 32 s, the largest process 2,440 MB. Of building them: `starknet`
173 s (2,768 MB one process, 5,217 MB the group, the highest group),
`imt` 134 s (2,986 MB, the highest process), `poseidon` 133 s, `mimc`
110 s, `tests/control` 100 s for its whole `check`.

**Not done, not known.**

- The checker takes no new node. Stage 1c is the reader of `do` and
  the first rules for a body that asks or stops.
- `Gen`'s refusal on `asksAll` has no test of its own.
- Whether the Boolean checks cost the kernel what they did was not
  measured check by check; the clean `make check` is 2.5% slower
  (1,361 s for 1,328 s), within what two runs differ by, and one
  process peaks no higher.
- `tests/meaning` holds samples, not proofs that a function is its
  kernel.

## The Merkle layer as written, on today's tool (d-1), 2026-12-11

Row 3 of the bar. Nothing of `src/` or `formal/` was changed: the
layer was written as an ordinary function, held to the library in
revm, and put through each part of the tool as it is, to see where it
passes and where it stops. All of it lies in
`.context/heldout/stwo/merkle/`, with a Makefile that fixes the
commands. Nothing is proved here.

### The function, its baseline and the measure

`formal/Merkle/Layer.lean` is one layer of
`MerkleVerifier._verifyInPlacePtr` with `Array Nat`, `for`, `if`,
`throw` and `keccakOf`: the pair test (`i + 1 < len` and the
positions differing in the low bit), the 26 bytes of witness read
from the call with `MerkleWitnessTooShort` where none is left, the
order by the position's low bit, the hash of 52 bytes, the parent
written at `out` in the arrays read, and the `break` at `i ≥ len`.
Where it is not the library's: the library sets a code, leaves the
loop and reverts later, and one layer alone reverts at once; the
arrays are copied from the call; a length of 2^32 or more is refused.

`baseline/src/LayerOnly.sol` is the library's inner loop, its lines
as they are, between a CALLDATACOPY of the two arrays and a hash of
each (solc 0.8.36, via-IR, 500 runs, as the verifier is built).

- `make model`: the Lean function, run as Lean with EthLib's
  Keccak-256 (`model/Run.lean`), beside the baseline in revm: 3,000
  random layers and 300 with the witness cut give the same bytes
  (3,004 return, 296 revert with `d8686529`). This holds the function
  to the library's layer by runs, and by nothing else.
- `make turn`: the gas of a turn, cut in `evmrun trace` at the last
  offset run exactly as often as the layer has turns
  (`tools/turn.pl`). The mix is the second fixture's: 401 turns with
  a witness at an even position, 401 at an odd, 72 pairs.

| A turn | even | odd | pairs | the mix |
|---|---|---|---|---|
| `LayerOnly` (solc) | 446.9 | 431.9 | 363.0 | 434.1 |
| `hot/merkle-jump.hex`, the bar | 348.1 | 335.1 | 291.0 | 337.4 (from the three: it takes its own calls) |
| `hot/merkle-select.hex` | 399.0 | 399.0 | 399.0 | 399.0 |
| the layer without its `throw`, built today (not the source, not proved) | 535.0 | 543.0 | 506.0 | 536.3: loses to all three |

### Where each part passes and where it stops

Four variants were read: the source, and three probes made from it
by one line each (`ProbeNoThrow`: the `throw` removed; `ProbeLate`: a
flag set there and the error raised after the loop; `ProbeFlag`: the
library's own shape, the flag set and `break`).

**The reader.** It reads the `if`/`else` inside the `for`, the `if`
inside that, `keccakOf` of two parts of 26 bytes, the four reads and
the two writes after the join (`ProbeNoThrow`, `ProbeLate`: 129 and
142 lines of graph). It refuses two things:

- the source: "the reader read Merkle.layer as a body that does not
  pass `Ap.checked`": a `throw` inside a `for` or an `if` of a
  function that keeps arrays. `Ap.comp` takes a requirement only
  outside them (`top`), and a loop or a join only of sides that ask
  nothing;
- `ProbeFlag`: "its sides do not give the same numbers and arrays to
  what follows": a `break` inside one side of an `if`.

Past the reader the same wall stands three more times: `exportArrays`
("a body that keeps arrays and asks is not laid out"), `GenArr`
("a requirement inside a body", four places) and `RefineArr`'s
`bodyOk` (`B.requires.isEmpty`). `ArrLoop.lean` does not have it: its
turn is stated for a body that asks (`turn_asks`, `aturn_fails`).

**The bounds.** None of the six accesses of the turn is laid without
its test: the facts have six `inside` lines for the body and no `BG`
line, and its bounds at the head are only that the length is at most
each array's. Why, in `bounds.rs`:

- `pos[i]`, `hash[i]`: `i < len` is the turn's stop, and a stop is
  assumed only after the turn. The reader's graph computes the turn
  and then chooses by the stop; reads only past a test are found for
  the first side of a stop that is an OR (`split_of`), and this stop
  is one test.
- `pos[i+1]`, `hash[i+1]`: `i + 1 < len` is a side of the `if`'s
  test, and a test of a path that is no requirement and no stop is
  not followed. `pos[i+1]` is read to compute that same test, so the
  test has to be laid a side at a time before the bound is of use.
- the writes at `out`: `out ≤ i` is among the shapes guessed, and is
  not kept, because what a turn leaves of `out` and `i` are choices
  by the stop and by the pair, and a turn's bounds are shown once for
  the way that goes on, not for each path through it.

`Facts.lean` has the reasons these need (`known`: a node the path's
tests settle; `neither`; `pick`: a choice whose test is settled), and
`GenArr` passes a branch's test into `withinOk` with the path. So the
gap is the finder's and the layout's first; whether `roundOwes` takes
a turn shown path by path is not known until tried.

**The optimizer.** `ProbeLate` is refused after 9 s: "operation 24:
no stack arrangement within reach: what it reads lies up to 18 deep
among the 18 values on the stack". `ProbeNoThrow` is built, in 500 s
(445 bytes; the model says 995 a call and 543 a turn, and `evmrun
diff` holds 3,000 calls to it and to the baseline: mean 14,532 for
10,418, 1.395 times). The first copy is one CALLDATACOPY; the second
stays a loop, its offset being no literal. In a turn:

- the hashes are laid with jumps: one KECCAK256 a turn, and five
  JUMPI. That part is not masked;
- all four reads come before the branch, `hash[i+1]` too, which a
  turn with a witness does not use;
- each access has its test: 8 LT and 8 MUL a turn, where the hand
  code has 3 LT and no MUL;
- the stop is computed first and carried as a flag to the end, each
  store masked by it;
- 39 DUP and 26 SWAP (195 gas) for the hand code's 15 and 9 (72) and
  solc's 23 and 25 (144).

A `throw` laid as a REVERT in place could not be tried: no graph with
one comes out of the reader.

**The checker.** `GenArr` refuses the code built for `ProbeNoThrow`,
after 8 s: "the sides of the branch on node 28 do not join". The two
sides (even, odd) each write the scratch words and hash, so they
remember different words at 32 and 58. `chooseOk` lets a join
remember less (`memSub`); `achooseOk` of `ArrLoop.lean` adds that both
sides remember the same, and `GenArr` builds the joined state with
one side's memory where `Gen.lean` takes what the sides have in
common. So no `if` whose sides hash different words passes today in
a function that keeps arrays, with or without a `throw`. The join
itself is of words only, as expected: `parent`, `i` and the offset of
the witness; no array is written inside the `if`.

### The plan of Step d

The goal: the source as it is, built and proved, a turn at 338 or
less on the mix; no rule for one kernel; `Lang.lean`, `Plain.lean`
and `Evm.lean` unchanged. Lines are estimates, the doubled figure in
brackets.

| | What | Where | Lines |
|---|---|---|---|
| d-2 | Bounds under a path: an access needed only where the turn goes on, for a stop of one test; an access under a side of a choice; a test that is an AND followed a side at a time; a turn's bounds shown for each path | `src/bounds.rs` | 250 (500) |
| d-2 | The layout to match: the stop's test first and the turn past it; a read under the side that needs it; an AND tested a side at a time where its second side pays for a read. Measured on `ProbeNoThrow` in revm | `src/arrays.rs`, `src/codegen/structured.rs` | 300 (600) |
| d-3 | A join of sides that remember different scratch words, the regions the same, with its soundness; the joined memory in the generator; a mutant; `ProbeNoThrow` proved | `ArrLoop.lean`, `GenArr.lean` | 200 (400) |
| d-4 | A requirement inside a turn and under an `if`, for a function that keeps arrays: the reader, the graph text, the copy against the kernel, the generator's failing way of a turn; the REVERT in place. The source proved | `DoArr.lean`, `Export.lean`, `RefineArr.lean`, `GenArr.lean`, `structured.rs` | 650 (1,300) |
| d-5 | A kernel under `tests/array` that takes both rules (a turn that asks, two sides that hash), its tamper cases, the record | `tests/array`, `docs/design/` | 150 (300) |

About 550 lines of Rust (1,100) and 1,000 of Lean (2,000).

What the gas would be, estimated from the instructions of a turn and
not measured: the six tests are about 116 gas of the even turn's 535
(four reads at about 14, two masked stores at about 30), the read not
needed about 12, so d-2 should leave a turn near 400 to 410. The 60
to 70 left to the bar are DUP and SWAP (about 43 against 24): eight
values of state are held on the stack across the turn. Nothing in
this plan is known to close that, and it is what to measure first
when d-2 is in.

Risks, the worst first:

- The bar may not be met by removing tests and lazy reads alone; the
  rest is the arrangement of the stack, where `cm31BatchInv` also
  stopped (130 gas).
- The search took 500 s for a body of 46 nodes, and refused a state
  one word wider at 18 deep. The source has the same width as
  `ProbeNoThrow`; a turn that asks adds a path.
- `roundOwes` may not take bounds shown path by path, and then a rule
  of `ArrLoop.lean` changes, not only the finder.
- `RefineArr`'s proofs are stated for bodies that ask nothing (three
  places); the failing way of a turn goes through each.
- The join rule needs a second user that is not this layer: zk-kit's
  `_verify` has a hash on each side of an `if` and keeps no array, so
  the second user has to be written under `tests/array`.

Not in the plan: a `break` inside a side of an `if` (the library's
own shape; the source as written here does not need it), the second
copy as one CALLDATACOPY (setup, not a turn), values kept in memory
across turns (c-4b, on hold).

### The runs

| Run | Exit | Seconds | Process peak | Group peak |
|---|---|---|---|---|
| `lake build` of the source (the reader) | 1, as recorded above | 8 | 1,268 MB | 1,326 MB |
| `adder lean` on `ProbeLate` | 1, as recorded above | 9 | with the next | with the next |
| `adder lean` on `ProbeNoThrow`, beside it | 0 | 500: past five minutes, not known beforehand and not asked | 1,784 MB | 2,755 MB |
| `GenArr` on `ProbeNoThrow` | 1, as recorded above | 8 | 1,287 MB | 1,331 MB |
| the probes built and exported | 0 | 2 | 1,297 MB | 2,656 MB |
| `make model`, 3,300 calls | 0 | 70 | 1,324 MB | 1,382 MB |

None was killed by the watch. The first export failed (exit 1) on an
import of the source, which does not build; the lines were removed.

## Bounds by the path, and reads where they are needed (d-2), 2026-12-11

`src/` alone: 685 lines added and 142 removed in seven files, nothing
of `formal/`, no artifact of `tests/` or `examples/` written. Nothing
is proved here, and today's Lean does not read what the probe's facts
now say: that is d-3.

### One mechanism

`split_of`, which knew a stop that is an OR of two tests, is gone.
In its place `bounds::needs` gives each node of a body the tests that
hold on every way that needs it: a side of a choice brings the
choice's test, a node two readers need keeps what their ways have in
common, and a stop's test holds false for what only the turn that
goes on needs. `Finder::paths` then proves each access under those
tests, to a fixed point, and four things come of it:

1. A stop of one test or of an OR: an access only the turn that goes
   on needs is proved with the stop's test false, and is laid past
   the stop with no test of its own.
2. A choice: a read one side alone needs is held (`Found::held`) and
   laid inside that side; a store is made by its choice
   (`Found::stores`) where a test of its way shows the index.
3. An AND or an OR whose first side pays for a read of the second:
   the test is cut (`Found::cuts`) and taken a side at a time, the
   read under the first. Where neither side pays for the other the
   test stays whole.
4. A turn's bounds: shown for each side of a test and joined (`BR b
   way t:s` in the facts), with the lower bound of a sum
   (`Why::AddDown`) and the shape `v + turns <= len` beside those
   `shapes()` had. `find` tries the plain reasons first and takes
   these only where they pay for more accesses, so a kernel that
   gains nothing keeps its facts to the byte.

`flatten` writes the accesses without their tests and records under
which tests each is good (`FGraph::held`, through `Lowered::held`).
The emitter keeps the tests of the way it is on and refuses a layout
that puts such an access where they are not shown: the optimizer's
own guard, with no counterpart in the checker yet. `shapes()` still
has its constants `(1,0)`, `(1,1)`, `(2,0)`: multiples read from the
body were not needed by anything here and were not tried.

Tests (`make test`: 81 of the library pass, 11 of them new): a read
held by a side, one both sides need not held, the AND cut, the OR not
cut, the store by its choice, the stop of one test, a bound kept side
by side with `addDown`, the two layouts of `arrays.rs`, and the
emitter laying a held read inside its side and refusing it outside.

### A turn, measured

`make -C .context/heldout/stwo/merkle turn` (`tools/turn.pl` over
`evmrun trace`); the probe is `adder lean out/no-throw.graph
artifacts no-throw --shapes 0`, 401 bytes.

| A turn | even | odd | pairs | the mix |
|---|---|---|---|---|
| `LayerOnly` (solc) | 446.9 | 431.9 | 363.0 | 434.1 |
| `hot/merkle-jump.hex`, the bar | 348.1 | 335.1 | 291.0 | 337.4 |
| `hot/merkle-select.hex` | 399.0 | 399.0 | 399.0 | 399.0 |
| the probe in d-1 | 535.0 | 543.0 | 506.0 | 536.3 |
| the probe now (not the source, not proved, one layout of a loop) | 367.9 | 377.9 | 427.0: loses to solc and to both hand codes | 378.3: under solc and the select, loses to the bar by 41 |

`evmrun diff baseline/out/LayerOnly.sol/LayerOnly.json
artifacts/no-throw.hex 2 0 baabd1ec in:out/rand.txt`: 3,000 calls
agree, mean gas 10,418 against solc's 10,775 (1.034; 14,532 in d-1).
`evmrun cost`: the model agrees on each call, 889 on the costlier
path.

The source will pay for what the probe leaves out, the test of the
witness's length: about 25 gas, so about 403 on the mix. An estimate.

The instructions of one turn (`tools/one-turn.pl`), a witness at an
even position, and a pair:

| | LT | MUL | SHL | MLOAD | MSTORE | KECCAK256 | JUMPI | JUMP | DUP | SWAP | PUSH | POP | ADD | gas |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| d-1 probe, even | 8 | 8 | 0 | 4 | 4 | 1 | 5 | 1 | 39 | 26 | 20 | 3 | 10 | 535 |
| the probe now, even | 2 | 0 | 3 | 3 | 4 | 1 | 5 | 1 | 22 | 13 | 20 | 4 | 9 | 369 |
| `LayerOnly`, even | 3 | 0 | 2 | 3 | 4 | 1 | 6 | 4 | 23 | 25 | 24 | 3 | 9 | 448 |
| `merkle-jump`, even | 3 | 0 | 2 | 3 | 4 | 1 | 5 | 2 | 15 | 9 | 25 | 1 | 9 | 349 |
| the probe now, a pair | 2 | 0 | 3 | 4 | 6 | 2 | 5 | 0 | 23 | 12 | 24 | 3 | 11 | 427 |

The six tests of d-1 are gone: two LT are left, the stop's and the
pair's, and the read not needed is not made.

### What is left to the bar

The gas of each is counted from the instructions and is an estimate:

- **A pair hashes twice** (427 against 291). The side taken when the
  test is not a pair's, the hash with a witness, is needed in two
  arms of the cut test, so it is computed before both and thrown
  away on a pair: a second KECCAK256 and two more MSTORE, about 60
  gas. What it needs is two failing tests that jump to one block. A
  pair is 72 turns of the mix's 874, so this is about 5 of the 41.
- **The join of the way that is no pair**: `POP SWAP3 POP SWAP5 POP
  SWAP6 POP SWAP3 SWAP5 PUSH2 JUMP`, about 34 gas of settling values
  that are dead or out of place for the loop's head.
- **The counter beside the stop**: the source is a bounded `for` with
  a `break`, and both are tested each turn: about 26 gas for the
  counter (`PUSH32 ADD`, `JUMPDEST DUP1 PUSH2 JUMPI`). The hand code
  has one test. That the counter cannot run out before the stop is a
  fact about the lengths, not shown today.
- **Three SHL where the hand code has two**: `i`, `i + 1` and `out`
  each shifted; `(i + 1) << 5` is `(i << 5) + 32`.
- DUP and SWAP apart from the join: 22 and 13 against 15 and 9. No
  SWAP in the turn is deeper than 6; the deepest DUP is 13.

Against these the probe saves one LT and its JUMPI that the source
will have. On the mix the join and the counter are most of the gap;
the pair is the row that loses to solc.

### The search

The first run with every shape was stopped at 728 s by the limit
given for it (12 minutes). `sample` of the process: 5,447 of 5,657
samples in `Emitter::lay_loop -> run_with -> arrangements`. A loop
with a state of nine is laid in 36 shapes, each the whole kernel
built again, 2.9 s against 145 ms for the plain shape, for each loop
and each form of the copies. `--reach` does not change it, and the
turn's branches are not where the time goes. `--shapes 0` (new: one
layout of each loop, the state in the source's order) builds the
probe in 2 s. What all 36 would give is not known.

### Nothing else moved

- `tests/array`'s four graphs, built into `/tmp/adder-dx/d2/after`:
  hex, facts, plan, low and gas equal to the committed artifacts, so
  no path is dearer and none cheaper; `sort-unique`'s stop was
  already taken a side at a time.
- `make rerun DIRS=tests/control` and `DIRS=tests/do`: every artifact
  rebuilt byte for byte (run before the new reasons were put behind
  `find`'s second try; neither directory has an array).

### What d-3 has to bring, and d-2b

The probe's facts hold lines today's Lean does not read: `addDown`
(two), a turn's bound by side (two), and accesses with no test under
a choice's test (six `BG` lines). `Facts.lean` and `ArrLoop.lean`
need a reason for the lower bound of a sum, `roundOwes` by side, and
a rule that a held access is reached only under its tests; beside
the join of sides with different scratch words that d-1 found.

d-2b is needed before the bar can be met: the join and the counter
are about 60 gas of each turn that is no pair, more than the 41 of
the gap, and the source adds about 25. Whether closing them reaches
338 is not known until it is measured. In order: the settling at a
join; the counter where the stop bounds it; one block for the two
failing tests of a cut; the arrangement
search (keep what a shape shares, or bound it) so that the default
needs no `--shapes 0`.

### The runs

| Run | Exit | Seconds | Process peak | Group peak |
|---|---|---|---|---|
| `adder lean` on the probe, every shape | killed at the limit of 12 minutes | 728 | 2,485 MB | 2,488 MB |
| the same, started by a command meant to fail fast, outside the watch | killed by hand | about 270 | not measured | not measured |
| `tests/array`'s four, first, with a stale binary | 0 from the script; `sort-unique` 101 (a panic in `lower.rs`, fixed) | 111 | 979 MB | 1,339 MB |
| the probe, first | 1: a bound not shown, fixed by `addDown` | 1 | not read | not read |
| `tests/array`'s four, second | 0 | 120 | 2,177 MB | 2,727 MB |
| the probe, `--shapes 0` | 0 | 2 | 149 MB | 152 MB |
| `make rerun DIRS=tests/control` | 0 | 19 | 25 MB | 35 MB |
| `make rerun DIRS=tests/do` | 0 | 50 | 686 MB | 696 MB |
| `tests/array`'s four, the last binary (twice) | 0 | 111, 108 | 2,352 MB, 2,318 MB | 3,501 MB, 3,093 MB |
| the probe, the last binary | 0, the same bytes | 2 | 152 MB | 154 MB |

Five short runs for the timing and the sample (100 s, 45 s twice,
25 s twice) were outside the watch and stopped by `timeout`.

## A loop's layouts priced before they are built (d-2b), 2026-12-11

`src/codegen.rs` and `src/codegen/structured.rs` alone; nothing of
`formal/`, no committed artifact written. Of the two things asked,
the first is done and the second is not started: it is designed
below. Nothing is proved here.

### What a build spent its time on

For each layout of a loop's state the whole kernel was built again
(`emit_shaped`), and a kernel that keeps arrays twice over, once to
learn where its arrays start. Four changes, none of which is about
one kernel:

1. **A deep search is asked once** (`DEEP`, `arrangements`). The
   state a loop starts from is arranged by a search as deep as a
   call's, from each of the 24 states of the beam, and every build
   of the kernel asked it again of the loops before the one being
   tried. Its answer is kept by all it reads. A deep search is not
   counted as work, so a kept answer changes no build. Alone: the
   probe from past 728 s to 148 s.
2. **A turn is priced before the kernel is built** (`turn_of`,
   `emit_laid`'s `scout`). One build with the layouts kept so far
   prices a turn of the loop in every layout to be tried, where the
   loop lies: a turn depends on the order of its state and on what
   lies under it, and on nothing else of the kernel. A layout is
   built only where its turn is no dearer than the turn kept, since
   a dearer one was never taken. The order of the candidates and the
   rule that takes one are unchanged. The price is the built turn's
   where the layout leaves under the state what the kept one does;
   a test holds it to that for every layout of two loops. To 76 s.
3. **Where the arrays start is asked of a build with one layout of
   each loop**: a layout moves the stack and no word of memory. The
   build with every layout is held to the answer, and asked itself
   where it differs. To 29 s.
4. `settle` no longer searches a second time from a stack of which
   nothing was dropped. Exact; 4 s of the probe.

Each layout is priced from the work the build had done when it
reached the loop (`WORK`): a build given a limit on its work would
else spend it on the first prices and call the rest not laid out.
That was found in the prices printed, after the first measures, and
put right; the probe is 42 s with it, every layout priced in every
build.

What is left of the probe's time is `settle_search` inside the
pricing: 376 searches that end at the limit of 400,000 layouts were
two thirds of the layouts looked at (counted by a print since taken
out, before the last change). A turn of nine words in an order its operations do not leave
it in needs more swaps than the search reaches, from each of 25
states. An exact answer for a layout that is given whole (the star
of transpositions) would end those at once, and would lay out turns
the search gives up on today; it changes builds, and was not tried.

### Measured

| Build (`adder lean`, to `/tmp`) | Before | Now | Process peak | Group peak | Output |
|---|---|---|---|---|---|
| the Merkle probe, default search | stopped at 728 s | 42 s | 1,491 MB | 1,493 MB | the bytes of d-2's `--shapes 0` |
| held-out `queries` | 498 s | 58 s | 1,349 MB | 1,352 MB | differs from the stored artifact, see below |
| `tests/array`'s four, side by side | 108 s | 49 s | 1,151 MB | 1,846 MB | three the same bytes; `sort-unique` 1 gas cheaper |
| `make rerun DIRS="tests/control tests/do"` | 69 s (19 and 50) | 69 s | 661 MB | 684 MB | every artifact byte for byte |

- `sort-unique`: the same build as before (487 bytes, 932), and
  then one more: with less work spent, the build with swaps to any
  depth is within the limit for trying (`Options::again`) for the
  form kept, and is 931 with no way dearer. `evmrun diff` against
  `SortUnique`: 5,001 calls agree, mean gas 12,673 (12,674) on
  `sort.txt`, 10,101 (10,102) on `words.txt`; `evmrun cost` agrees,
  931. The committed artifact is the old one, so `make rerun` on
  `tests/array` will say it differs until d-3 builds it again.
- `queries`: 773 bytes and 1,509 against the stored 784 and 1,556,
  which is from before d-2. `evmrun diff` against `SampleOnly`, the
  four files: all agree; mean gas 24,804 (25,786), 30,554 (31,677),
  50,769 (52,315), 30,380 (31,387); `evmrun cost` agrees. How much
  of this is d-2's and how much the retry's is not known: the build
  of d-2 alone is 498 s and was not run.
- `make test`: 82 of the library pass, one new.

### The probe by the default search

The bytes are those of `--shapes 0`, so every figure of d-2 stands:
even 367.9, odd 377.9, pairs 427.0 (loses to solc's 363.0 and to
both hand codes), the mix 378.3 (loses to the bar's 337.4 by 41);
3,000 calls agree with `LayerOnly`, the model agrees at 889; the
counts of a turn are the table of d-2 (`make turn`, `tools/
one-turn.pl` on `even-48.txt` and `pairs-48.txt`, run again).

What the search says of the layer's loop, a state of eight words
and the counter: of the 18 orders, the plain one (the counter on
top) is priced 437 and kept, and the other 17 are dearer, 443 to
478. So the order at the loop's head is not
what the join costs. The settling at the join of the way that is no
pair (`POP SWAP3 POP SWAP5 POP SWAP6 POP SWAP3 SWAP5`, 4 POP and 5
SWAP, about 23 gas, and the JUMP) is there in the best order: it is
the first side laid out that fixes where the sides meet (`side`:
`join.meet`), dropping what is dead, and the other sides settle to
that. The DUP and SWAP of an even turn stay 22 and 13 against the
hand code's 15 and 9.

### Two arms on one block: not built

Asked for d-2b and left, by the leave given for it: the first part
changed two artifacts' bytes, and this one is not a change of the
search but of what a plan can say. What it takes:

- Today a cut test is two choices, `Ite(a, Ite(b, x, y), y)`, and
  `sides` gives a node two arms reach to the region around both:
  `y` is computed before the first test. One block for both arms
  needs `y` in a region of its own with two ways in.
- The plan is a tree: `FORK`, `ELSE`, `THEN`, `JOIN`. A block two
  JUMPIs reach needs a line of its own (the second test's `ELSE`
  naming the first's), and the checker a rule for it in d-3: the
  stack at both jumps the same, tag for tag, which the emitter can
  hold by laying the second test with nothing left of its side
  above what the first test saw.
- The cost model stays a tree, the block counted in each arm. A
  requirement inside the block would have two prices up to its
  REVERT (`dearer`), so such a block stays as it is today.

Estimated at 300 to 400 lines in `structured.rs` with its tests; on
the mix it is about 5 of the 41, and it is what makes the row of
pairs win or lose against solc (427 against 363).

### The runs

None was killed or stopped. Every `adder` run was under the watch;
the first, with `timeout` inside its script, was measured at 2 MB,
which is the wrapper's and not the build's: 148 s, peak not known.

| Run | Exit | Seconds | Process peak | Group peak |
|---|---|---|---|---|
| the probe, deep searches kept | 0 | 148 | not measured | not measured |
| the probe, turns priced first | 0 | 75 | 1,529 MB | 1,532 MB |
| the probe, sampled | 0 | 78 | 1,534 MB | 1,537 MB |
| the probe, a branching turn priced once an order | 0 | 76 | 1,516 MB | 1,518 MB |
| the probe, no second search | 0 | 72 | 1,519 MB | 1,522 MB |
| the probe, settles counted | 0 | 73 | 1,518 MB | 1,521 MB |
| the probe, arrays placed by a plain build | 0 | 29 | 1,502 MB | 1,505 MB |
| `tests/array`'s four | 0 | 49 | 1,145 MB | 2,189 MB |
| `queries` | 0 | 57 | 1,375 MB | 1,377 MB |
| `make rerun`, control and do | 0 | 56 | 681 MB | 765 MB |
| the probe, prices printed | 0 | 28 | 1,505 MB | 1,507 MB |
| before the prices' work was put right: the probe | 0 | 27 | 1,502 MB | 1,505 MB |
| the same: `tests/array`'s four | 0 | 49 | 1,158 MB | 2,170 MB |
| the same: `queries` | 0 | 57 | 1,405 MB | 1,407 MB |
| the same: `make rerun`, control and do | 0 | 50 | 691 MB | 714 MB |
| the probe, prices printed again | 0 | 42 | 1,514 MB | 1,516 MB |
| the last binary: the probe | 0 | 42 | 1,491 MB | 1,493 MB |
| the last binary: `tests/array`'s four | 0 | 49 | 1,151 MB | 1,846 MB |
| the last binary: `queries` | 0 | 58 | 1,349 MB | 1,352 MB |
| the last binary: `make rerun`, control and do | 0 | 69 | 661 MB | 684 MB |

## Dead copies dropped toward where the sides meet (d-2c), 2026-12-11

`src/codegen.rs` and `src/codegen/structured.rs` alone; nothing of
`formal/`, no committed artifact written, no line of a plan new.
Nothing is proved here.

### What the join cost, found again

d-2b said the settling of the way that is no pair came of the first
side fixing where the sides meet. The stacks that arrive, printed,
say otherwise. Where the sides of the layer's turn meet:

- the pair's side comes first with `7 5 8 6 3 44 1 40 60 14 17x 42`
  (`x`: nothing reads it) and leaves `7 5 8 6 3 44 1 40 60 14 42`;
- the other comes with `7 5 8 6 3 2x 1 0x 60 14 16x 42 44 40 18x`.
  Words 44 and 40 are two of the state: the pair leaves them as
  they were, in their places; this side computed them anew, on top,
  and the old ones lie dead where the new are wanted.

Four dead copies, one on top: a POP, and for each of the other
three a swap and a POP, 17 gas, is the least any layout to meet in
costs this side, and with the new word swapped into the old one's
place that is also all it takes to be in the pair's layout. The
pair's side has one dead copy under its top: 5 gas, its least. So
no other choice of where to meet is cheaper for either side, and
the choice was left as it is. What cost the 6 gas more was
`dropping_first`: with three dead copies in a stack of twelve it
drops them the shallowest first, before any search (the search does
not reach that far), and each swap then put on top whatever lay
there: `POP SWAP3 POP SWAP5 POP SWAP6 POP`, and two swaps to put
right the three words that had so changed places.

### The change

`cleared_toward` (`codegen.rs`): the copies are dropped as before,
but where the value on top is one the layout wants at a place a
dead copy now holds, that copy is the one swapped up and dropped.
The stack is laid beside the layout from the bottom to find those
places. `dropping_first` takes a layout where it is known whole
(where sides meet, where a turn that leaves goes out, where a turn
or a function ends), tries both ways of dropping, and keeps the
cheaper; where one is as cheap and already there, no search is
made. It is asked only where `dropping_first` already dropped
first: a kernel that keeps arrays, with five dead copies or three
in a stack of twelve. A search that failed after the plain dropping
may now be answered, so more layouts of a loop get a price.

Tests (`make test`: 84 of the library pass, two new): the three
words computed anew go into the places of the old for one swap
each, where the plain dropping leaves three out of place for the
same price; and with no value above wanted at a dead copy's place
the dropping is the plain one.

### Measured

`make -C .context/heldout/stwo/merkle turn`; the probe by the
default search, 397 bytes (401).

| A turn | even | odd | pairs | the mix |
|---|---|---|---|---|
| `LayerOnly` (solc) | 446.9 | 431.9 | 363.0 | 434.1 |
| `hot/merkle-jump.hex`, the bar | 348.1 | 335.1 | 291.0 | 337.4 |
| `hot/merkle-select.hex` | 399.0 | 399.0 | 399.0 | 399.0 |
| the probe in d-2b | 367.9 | 377.9 | 427.0 | 378.3 |
| the probe now (not the source, not proved) | 361.9 | 371.9 | 427.0: unchanged, loses to solc and to both hand codes | 372.8: loses to the bar by 35 |

`evmrun diff` against `LayerOnly`, `in:out/rand.txt`: 3,000 calls
agree, mean gas 10,655 (10,775 in d-2b; solc 10,418, so the whole
call still loses by 2.3%: the setup, not the turn). `evmrun cost`:
the model agrees, 889.

A turn's instructions (`tools/one-turn.pl`, `even-48.txt` and
`pairs-48.txt`):

| | LT | MUL | SHL | MLOAD | MSTORE | KECCAK256 | JUMPI | JUMP | DUP | SWAP | POP | gas |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| even, d-2b | 2 | 0 | 3 | 3 | 4 | 1 | 5 | 1 | 22 | 13 | 4 | 369 |
| even, now | 2 | 0 | 3 | 3 | 4 | 1 | 5 | 1 | 22 | 11 | 4 | 363 |
| `merkle-jump`, even | 3 | 0 | 2 | 3 | 4 | 1 | 5 | 2 | 15 | 9 | 1 | 349 |
| pairs, d-2b and now | 2 | 0 | 3 | 4 | 6 | 2 | 5 | 0 | 23 | 12 | 3 | 427 |

The end of the way that is no pair was `POP SWAP3 POP SWAP5 POP
SWAP6 POP SWAP3 SWAP5 PUSH2 JUMP` and is `POP SWAP6 POP SWAP7 POP
SWAP1 POP PUSH2 JUMP`. The pair's way has the same instructions as
before.

| Build (`adder lean`, to `/tmp/adder-dx/d2c`) | d-2b | Now | Process peak | Group peak | Output |
|---|---|---|---|---|---|
| the Merkle probe, default search | 42 s | 52 s | 1,548 MB | 1,550 MB | 397 bytes, a turn 6 gas cheaper |
| `tests/array`'s four, side by side | 49 s | 56 s | 1,136 MB | 1,881 MB | the bytes of d-2b, all four |
| held-out `queries` and `cm31`, side by side | 58 s (`queries` alone) | 63 s (`queries` 62, `cm31` 14) | 1,483 MB | 2,166 MB | `cm31` the stored bytes; `queries` 771 bytes (773) |
| `make rerun DIRS="tests/control tests/do"` | 69 s | 72 s | 689 MB | 714 MB | every artifact byte for byte |

- `queries`: the model's costlier path is 1,509 as before; a turn
  of one loop is 744 (746) and one side of a branch saves 6 more.
  `evmrun diff` against `SampleOnly`: all agree, mean gas 24,798
  (24,804), 30,548 (30,554), 50,763 (50,769), 30,375 (30,380);
  `evmrun cost` agrees. No way is dearer in the model's file.
- The builds are slower by 5 to 10 s: two ways of dropping are
  priced where there was one, and layouts that had no price have
  one. `sort-unique` is as in d-2b: 1 gas under its committed
  artifact, for the reason given there.

### What is left at the join

Not the layout: the dead copies themselves, 22 gas on the way that
is no pair and 5 on the pair's.

- A word of the state one side changes and the other keeps (two
  here): the new value is computed from a copy, on top, and the old
  one dropped for a swap and a POP, 5 gas each. Changed in place it
  would cost nothing; the scheduler copies because the old value is
  still read after.
- A value computed before the branch that one side alone reads
  (16 or 17, one on each way): 5 gas where it is dropped.
- What the second test of the cut read (18): a POP.

These are the scheduler's and the regions', not the join's, and
belong with the block two arms share (d-2d).

### The runs

None was killed or stopped; all under the watch.

| Run | Exit | Seconds | Process peak | Group peak |
|---|---|---|---|---|
| the probe, `--shapes 0`, arriving stacks printed (twice) | 0 | 2, 2 | 143 MB | 146 MB |
| the probe, the copy sought by where it would end | 0 | 45 | 1,503 MB | 1,506 MB |
| the probe, the stack laid beside the layout | 0 | 52 | 1,474 MB | 1,475 MB |
| the probe, no search where the answer is known | 0 | 51 | 1,513 MB | 1,515 MB |
| `tests/array`'s four | 0 | 56 | 1,136 MB | 1,881 MB |
| `queries` and `cm31` | 0 | 63 | 1,483 MB | 2,166 MB |
| `make rerun`, control and do | 0 | 72 | 689 MB | 714 MB |
| the last binary: the probe | 0 | 52 | 1,548 MB | 1,550 MB |

The array tests and the held-out two were built by the binary
before the unit tests were added, which changed no line outside
them; the probe and the rerun are of the last.

## One block for two tests (d-2d), 2026-12-11

`src/codegen/structured.rs` and one function of `src/arrays.rs`;
nothing of `formal/`, no committed artifact written, `evmrun` as
it was. Nothing is proved
here, and what is built has two lines of a plan no checker reads
yet. This is the last stage that changes `src/` alone: d-3 and d-4
take the source as written.

### What is laid out

A test cut in two (d-2) has one value on two of its three ways.
Where either test is enough that is `Ite(a, s, Ite(b, s, r))`, the
value `s` on the taken side of both; where both must hold it was
`Ite(a, Ite(b, r, s), s)`, and `choice` (`arrays.rs`) now writes
that the same way round, each test for not holding: `Ite(not a, s,
Ite(not b, s, r))`, where `not` of an ISZERO is what it is the
ISZERO of, and else an ISZERO, 3 gas. `sides` gave what computes
`s` to no arm, so it was computed before the first test, on every
way, or twice. Now:

- `shared_pairs` finds the branches two and two: each choice of the
  first has on its other side a choice of the second that nothing
  else reads, with the same value on the side taken. No branch is
  in two pairs.
- `sides` gives what only those taken sides reach to the first's
  taken region: the block.
- `fork`, at the first test, keeps what the block reads alive
  through the second test, lays the second test and its other side,
  then the second's taken side just before the block, so that it
  falls into it, and the block at one JUMPDEST. The first test's
  JUMPI goes to that JUMPDEST.
- The two come to the block with one stack, name for name: the
  second test's way is settled to the layout of the first's. Where
  the first's stack holds a value the block does not read and the
  second's way has used, the layout is the stack without it: the
  first's way drops it and jumps over the second's start.
- The block is laid out with neither test known: a read held to a
  bound that needs either is refused there, and the kernel is laid
  out as before.

`emit_laid` builds each layout both ways and keeps the plain one
only where its costlier path is cheaper. The block is not tried
with `late`, `needed` or a jump by a table.

Not shared: two tests that are no cut of `bounds` with the value on
the other side of both, or on the taken side of one and the other
side of the other (a choice in a choice written so in the source,
with no array behind it: nothing turns it); and a third test that
leads to the same value. They are laid out as before.

A cut where both must hold, by a run: an array of n entries, and
where word 0x20 is below n and the entry there is word 0x40 that
word, else the square of word 0x60 more than it. 82 bytes, one MUL
in the code, `INTO` and `BLOCK` in its plan; `evmrun cost` on 4,000
calls agrees, all 4 ways taken, 154 on the costlier. No kernel of
`tests/` or held out has such a cut: this and the unit tests are
its only users.

### A requirement in the block

A requirement under both tests is a required `Ite` on each, and is
a pair like any other: it is tested once, inside the block, and its
REVERT lies once in the code. The price is right by one mark. The
second test's mark says how much less its taken side costs than the
other up to the block's end, and the first's the same of its own;
a call that fails in the block has paid, up to the REVERT, what the
way it came by costs to the block and what the block costs to the
test, and the first is what the marks of the sides already say. So
`revert <at> <upto> <tail>` is one line, `upto` by the first
test's way, and `evmrun cost` reads it as it reads any other.
Nothing of `evmrun` changed.

Checked by a run, not only by the model: the kernel of the unit
test (two words tested, a third squared or one more, a fourth it
must be below), its layout with the requirement inside the block
written out from the test and held to its file by `evmrun cost` on
4,000 calls with the tested words 0 or 1: 2,381 return, 1,619
revert, each at the price of the way it took, all 8 ways taken,
167 on the costlier path. The same kernel through `adder lean`
keeps another layout, 170, where the block computes what is
required and the test lies after the sides meet; its file agrees
too. Why the search keeps the dearer was not looked into: the
layout with the choices of one test as one branch goes in only
where no way is dearer, a failing one included.

### The plan's two lines

For d-3, and no more than it needs:

```
FORK a ...          the first test
ELSE
FORK b ...          the second
ELSE
SEG ...             neither holds
THEN
SEG n :             b holds: to the block's stack
INTO                and on into the block of the FORK around
JOIN ...
THEN
[SEG n : ]          a holds, where its stack has more: dropped
BLOCK               the JUMPDEST both come to, with one stack
...                 the block
JOIN ...
```

`INTO` ends the taken side of the inner `FORK` in place of that
side's own code; the inner `JOIN` then names what the other side
and the block leave. `BLOCK` is the place the checker has two
states for and must find equal: the rule to prove is that of
sides meeting, said of a place inside a side. It needs a second
user under `tests/` beside the layer.

### Measured

`make -C .context/heldout/stwo/merkle turn`; the probe by the
default search, 384 bytes (397).

| A turn | even | odd | pairs | the mix |
|---|---|---|---|---|
| `LayerOnly` (solc) | 446.9 | 431.9 | 363.0 | 434.1 |
| `hot/merkle-jump.hex`, the bar | 348.1 | 335.1 | 291.0 | 337.4 |
| `hot/merkle-select.hex` | 399.0 | 399.0 | 399.0 | 399.0 |
| the probe in d-2c | 361.9 | 371.9 | 427.0 | 372.8 |
| the probe now (not the source, not proved) | 351.9: loses to the bar by 3.8 | 347.9: by 12.8 | 317.0: under solc by 46, loses to the bar by 26 | 348.2: loses to the bar by 10.8 |

`evmrun diff` against `LayerOnly`, `in:out/rand.txt`: 3,000 calls
agree, mean gas A (solc) 10,418, B (ours) 10,114, 0.971; it was
10,655, 1.023. `evmrun cost`: the model agrees, 805 (889), every
call at the price of its way.

A turn's instructions (`tools/one-turn.pl`, `even-48.txt` and
`pairs-48.txt`):

| | LT | SHL | MLOAD | MSTORE | KECCAK256 | JUMPI | JUMP | DUP | SWAP | POP | gas |
|---|---|---|---|---|---|---|---|---|---|---|---|
| even, d-2c | 2 | 3 | 3 | 4 | 1 | 5 | 1 | 22 | 11 | 4 | 363 |
| even, now | 2 | 3 | 3 | 4 | 1 | 5 | 1 | 20 | 11 | 2 | 353 |
| `merkle-jump`, even | 3 | 2 | 3 | 4 | 1 | 5 | 2 | 15 | 9 | 1 | 349 |
| pairs, d-2c | 2 | 3 | 4 | 6 | 2 | 5 | 0 | 23 | 12 | 3 | 427 |
| pairs, now | 2 | 3 | 4 | 4 | 1 | 4 | 1 | 19 | 8 | 1 | 317 |

A pair's turn hashes once: the second hash was the block computed
ahead on that way too. What is left to the bar is copies: 20 DUP
and 20 PUSH on the even turn against the hand code's 15 DUP.

| Build (`adder lean`, to `/tmp/adder-dx/d2d`) | d-2c | Now | Process peak | Group peak | Output |
|---|---|---|---|---|---|
| the Merkle probe, default search | 52 s | 66 s | 1,551 MB | 1,552 MB | 384 bytes (397) |
| `tests/array`'s four, side by side | 56 s | 55 s | 1,068 MB | 1,842 MB | the bytes of d-2c, all four |
| held-out `queries` and `cm31`, side by side | 63 s | 63 s (`queries` 63, `cm31` 15) | 1,346 MB | 1,865 MB | the bytes of d-2c, both |
| `make rerun DIRS="tests/control tests/do"` | 72 s | 70 s | 628 MB | 654 MB | every artifact byte for byte |

The probe is 14 s slower: a kernel with such a pair is laid out
both ways for each layout tried (an estimate of where the time
goes; the two were not timed apart). No kernel of `tests/array`,
`tests/control`, `tests/do` or the held-out two has such a pair
kept, so their gas is as it was and was not run again;
`sort-unique` is still 1 gas under its committed artifact (d-2b).

### The runs

None was killed or stopped; all under the watch. The three by hand
ended inside the watch's first second, so it read no peak. The
first four of the eight long ones are of the binary before the cut
where both must hold was turned; the last four of the last source
outside the tests, and the probe's bytes, `.gas` and plan are the
same in both, so the turn was measured once.

| Run | Exit | Seconds | Process peak | Group peak |
|---|---|---|---|---|
| the probe, `--shapes 0`, the second's side jumping to the block | 0 | 2 | 146 MB | 149 MB |
| the probe, `--shapes 0`, the second's side before the block | 0 | 3 | 145 MB | 148 MB |
| the kernel by hand, words at wrong offsets | 0 | 1 | not read | not read |
| the kernel by hand | 0 | 0 | not read | not read |
| the probe, default search | 0 | 65 | 1,535 MB | 1,537 MB |
| `tests/array`'s four | 0 | 52 | 1,203 MB | 1,882 MB |
| `queries` and `cm31` | 0 | 65 | 1,507 MB | 2,183 MB |
| `make rerun`, control and do | 0 | 81 | 704 MB | 928 MB |
| the kernel by hand where both must hold | 0 | 0 | not read | not read |
| the last binary: `tests/array`'s four | 0 | 55 | 1,068 MB | 1,842 MB |
| the last binary: `queries` and `cm31` | 0 | 63 | 1,346 MB | 1,865 MB |
| the last binary: the probe, default search | 0 | 66 | 1,551 MB | 1,552 MB |
| the last binary: `make rerun`, control and do | 0 | 70 | 628 MB | 654 MB |

`make test`: 87 of the library pass, three new: two tests lead to
one block; a requirement in it is tested once, with one mark and
the same gas up to it by either test; a cut where both must hold
leads to one block. The test of how such a cut is written
(`arrays.rs`) was brought to the new shape.

## The probe proved (d-3), 2026-12-11

`formal/Adder/` and the generators; `Lang.lean`, `Plain.lean`,
`Evm.lean` and `Check.lean` are as they were, to the line. Of `src/`
two comments of `bounds.rs` that said the checker did not read what
it now reads. `Merkle.probeNoThrow_bytecode` (held out) states of
every call that the 384 bytes of d-2d do what `ProbeNoThrow.layer`
says, on `propext` and `Quot.sound`.

What that does not cover: the probe is not the source (no `throw`
where the witness is short: d-4); the hash is a parameter; no gas;
that the function is the library's layer is a run in revm against
`LayerOnly`, 3,000 calls.

### What was asked for and what it took

Four things d-2 to d-2d wrote that no Lean read. Two needed a rule,
both small and neither in `Check.lean`; two needed none.

| What the facts or the plan say | What reads it | New in the library |
|---|---|---|
| `addDown`: a sum at least the two added | `Why.addDown` of `Facts.lean`: where `a + b + 1 <= W` follows from the bounds named | the reason and its case of `derive_sound`, 30 lines |
| an access under a test that is an ISZERO (`known:7` where the path tested node 8, the ISZERO of 7) | `flip_known` of `ArrLoop.lean`: a way that tested an ISZERO knows of the node under it; `GenArr` gives each path the fact (`learn`) | `flipOk` and `flip_known`, 35 lines |
| a turn's bounds a side of a test at a time (`BR b way t:s`) | `round_sound` as it is, stated where the path first settles the side, as a `have` the rest of the turn is under | nothing |
| sides that wrote different scratch words, and sides whose values are a choice on another node than the one tested | `aread_regions` as it is: each side read as the state both are, on what its way knows | nothing |
| `INTO`, `BLOCK` | the plan's reader: the block is written out in each way that comes to it | nothing |

**The join.** `achooseOk` asks the same memory of both sides and a
choice on the node the branch tested. The block's two sides hash
the same two words in opposite places, and the turn's choices are
on `ISZERO (OR a b)` where the code tests `a` and then `b`. Neither
needs a rule: `areadOk` (c-3) already reads a state again under
what a path knows, a slot as a choice its tests settle (`signOf`
goes up through an ISZERO and an OR) and memory through `viewOk`,
which lets the bytes below the regions go where they are covered
by what is forgotten there. So a join is `achooseOk` where that
holds, as before and to the byte for the artifacts there are, and
else two `areadOk`, one a side, each with the facts of its way. The
generalised `achooseOk` that was planned was not written.

**The block.** Whether one continuation can be proved once from a
state both ways come to was the first thing looked at. It cannot be
quite that: where the block ends, what its values are depends on
the way that came (by the first test they are the outer choice's
taken side; by the second, the inner choice's, and that the outer's
other). So the plan's reader (`parsePlan`) writes the block into
both ways, and the plan is a tree again: `FORK a [ELSE FORK b [ELSE
x] [THEN pad; block]] [THEN block]`. Nothing after the reader knows
of `INTO` or `BLOCK`, the block's pieces are checked once for each
way, and no rule is of a place two
ways come to. `Gen.lean` reads plans by the same function, so a
kernel with no array would be read the same way; none of `tests/`
or `examples/` has such a plan.

**A turn's bounds by side.** `round_sound` concludes that the next
turn's bounds hold, which says nothing of the machine or of the
way. `GenArr` states it at the start of the first side whose facts
settle the test the bounds are shown on (`Ends.round`), names it
(`rd`), and carries the name past each join where both sides have
it; the end of the turn takes the name where it would have proved
the round. Stated alone it has nothing to take its body and its
turn from, and the elaborator then unfolds the body to look for
them: they are given (`B :=`, `r :=`, `σ :=`). `flip_known` takes
the way as a Boolean of its own for the same reason.

### What refuses

`FactsTest.lean`: `addDown` with the bound that the two are a word
gives the bound and what follows from it; without it, with `<= W`
where `< W` is needed, and of a node that is no sum, nothing.
`flipOk` of another node, of a node that is no ISZERO and of the
ISZERO of the ISZERO: false; `flip_known` used once.

Mutants, each refused by the generator and then by Lean's kernel:

| Rule | Mutant | In |
|---|---|---|
| `flipOk` | a test said to be the ISZERO of another node | `sortUnique`, `runMax`, the probe, the four held-out arrays |
| `areadOk` where sides meet | a side met as what it is where its tests came out the other way; met without how they came out | the probe |
| `roundOwes` | kept on the path its tests came out the other way (a side's bounds on the other side) | all, and by side in the probe |
| `withinOk` | a bound it is owed from left out | all; with `addDown` among them in the probe |

`turned`, which turns a path's last test round for a mutant, turns
with it what the test told of the nodes under it: without that the
mutant of `signOf` was accepted, and `make tamper` said so.

Users, counted honestly. `flipOk`: two of `tests/array`, and the four arrays
and the probe held out. The join by `areadOk`, a turn's bounds by side, `addDown`
and a plan with `INTO`: the probe alone, which is held out, so
under `tests/` and `examples/` none. d-5's kernel is to take all
four.


### Measured

No code of the probe changed: the 384 bytes are d-2d's, and so are
its turns (351.9, 347.9, 317.0, 348.2 on the mix; the table of
d-2d). What d-3 adds to that row is the theorem.

| | Before | Now | By |
|---|---|---|---|
| the probe | built, not proved | `probeNoThrow_bytecode`, 105 `decide +kernel`, 128 mutants refused | `lake build Merkle.Statements`, the probe's `make tamper` |
| `sortUnique` of `tests/array`, the costlier path | 932 | 931 | `sort-unique.gas`, held to each call by `make check` |
| `layer`, `runMax`, `batchInverse` of `tests/array` | | the same bytes | `make rerun` |
| held-out `queries`, bytes | 784 | 771 | `make heldout` |
| its costlier path by the model | 1,556 | 1,509 | `evmrun cost` in `make heldout` |
| its mean call, the four files of inputs | 25,786 on the first (c-3's record); the others were not kept | 24,798, 30,548, 50,763, 30,375 (solc 59,436, 75,142, 131,166, 76,662) | `evmrun diff` in `make heldout` |
| held-out `sort` | 487 B, 932 | the same: its artifact was not rebuilt, so it is one gas dearer than `tests/array`'s | `make heldout` |
| held-out `cm31` | 6,082 against solc's 5,952 | the same, 1.022: loses | `make heldout` |

All of it is measured; nothing here is an estimate.

### The runs

None was killed or stopped, and none passed a limit. Where a line of
`runs.txt` is numbered, the runs before it ended with an error of
Lean in the log (the watch keeps the script's exit, which was 0):
each is one of the corrections above. Printing the parsed plan to
find how `fill` was called was a Lean script of a second, run twice
with nothing measured of it.

| Run | Exit | Seconds | Peak, MB | Group, MB |
|---|---|---|---|---|
| `GenArr` on the probe, seven times | 0 | 6 to 17 | 1,296 | 1,352 |
| the probe's artifact and statement built, three times | 0 | 9 to 21 | 1,969 | 2,033 |
| the probe's proofs and tamper | 0 | 7 | 1,346 | 1,410 |
| `lake build Adder.FactsTest`, three times | 0 | 1 to 2 | 767 | 828 |
| `tests/array`: proofs written and built | 0 | 12 | 2,048 | 4,611 |
| `tests/array`: proofs and tamper | 0 | 17 | 1,358 | 1,423 |
| held-out arrays: proofs written and built | 0 | 12 | 2,051 | 4,996 |
| `make check`, two at a time | 0 | 272 | 2,523 | 4,823 |
| `make rerun`, four at a time, after the artifacts' commit | 0 | 512 | 1,345 | 1,971 |
| `make heldout` | 0 | 54 | 1,954 | 4,965 |

## The layer as written, built (d-4), 2026-12-11

`Merkle.layer` of `Layer.lean`, not a line of it changed, goes through
the reader, `exportArrays` and `adder` to 410 bytes that agree with
`LayerOnly` on 3,000 random calls and on 300 whose witness is short,
296 of those reverting with `d8686529`. Its `REVERT` is in place, in
the block the two tests share, and the path of a pair costs what the
probe's does. **It is not proved**: `GenArr` still refuses a body that
asks, and that is d-4b. `Lang.lean`, `Plain.lean`, `Evm.lean` and
`Check.lean` are as they were, to the line.

What is proved here is in the library alone: that the kernel the
reader makes is the function (`arr_plain`, restated and proved again
with requirements in a turn and on a side), and that a copy whose
bodies ask what the source's ask computes the same (`RefineArr.lean`).
Neither says anything of the 410 bytes: that they do what the function
does is so far 3,300 calls in revm.

### What is read

A `throw` in a function that keeps arrays was a requirement of the
kernel only at the function's top. Now:

| Where the `throw` stands | What the reader makes of it |
|---|---|
| on a side of an `if` | a requirement on a chain of choices (`gcomp`, `gchain` of `DoArr.lean`): the node asked where every test around it came out its side's way, the number 1 elsewhere; `Expr.guard` of `Do.lean` is the same shape |
| in a turn of a `for` | a requirement of the loop's body (`Kernel.Body.requires`), on such a chain where it is under the turn's `if`s; and the kernel asks that the loop ran (`Req.ran` on the loop's first node) |

What is still refused, each by `Ap.checked` and with a test of the
refusal in `ReadTest.lean` where one was written (`filledIf`):

- a `for` whose turn raises, itself on a side of an `if`, or inside
  another turn's function. It would be `Req.ranIf`; none is made, and
  `reqsRanOkA` reads none.
- a `for` whose turn raises and that has no state.
- a `throw` in a function called (`@[plain_fn]`) that keeps arrays.
- a bound learned from a requirement on a side: only one at the top
  gives a bound (`learnB`), so an array made after a `throw` under an
  `if` has no length the reader knows.

`Ap.run` did not change: it already raised wherever a `.req` stood.
`Ap.comp` takes the tests it is under (`gd`), and `ArrPlain.lean`'s
`Sound` says of each constructor two things where it said one: under
its tests the run is the first failure of what it asks or else what
follows, and where nothing fails the nodes are the values. `arr_plain`
is stated as it was, 1,684 lines to 2,311.

`exportArrays` prints a body's `Q` line and the kernel's `ran:`; it
refused both.

### The upper check

`endsOkA` asked that neither body asks. It asks now that the copy's
requirements are the source's, one for one under the map and with the
same bytes (`reqsOkA`, which the kernel's requirements already went
by), and `turn_same` and `applied_same` take the first failure from
`fails_same`. For a kernel that asks that a loop ran there is
`reqsRanOkA` with `arr_refine_ran`: the copy's node is the source's
loop under the map by `sentOk`, the rule every plain node goes by, so
it fails where the source's does (`failureAt_sent`).

One thing is narrower than it could be. `LoopsKeep` says an array a
loop keeps is, after the loop, the array before it, and of a loop that
failed that is false (`Ended.arrs` of a failure is empty). So a body
that asks is said to keep nothing: `endsOkA` holds the certificate to
that (`keptOf K K.level` empty). The layer loses nothing by it. A
kernel that reads, after a loop that may fail, an array the loop only
read would: its copy could not name the array before the loop.

The text `GenArr` writes did not change, so no artifact of `tests/` or
`examples/` was written again. `arr_refine_ran` has no user until d-4b.

### The optimizer: three things, none of them the layer's

The layer was refused at first ("an entry with no test of its
index"), then built 12 gas dearer on every path than it had to be.

1. **A choice only a requirement reads does not lead its tests.**
   `grouped` gives the choices on one test one branch, led by the
   first. The requirement's chain came first, alone, and the state's
   choices on the same test became a second group, so the read of
   `pos[i+1]` was under neither. A choice read only by requirements
   now waits for the first that gives a value.
2. **A read kept on its side passes other reads.** `passes` held a
   read of an array to its side only if nothing on memory lay between
   it and its branch. Another `MLOAD` is nothing a read has to stay
   behind.
3. **A turn that keeps arrays is laid out in the source's order.**
   `ordered` puts what a turn asks before the rest, the first asked
   first. In such a turn the reader writes a requirement's nodes where
   the source asks, under its tests, and moving them first took the
   test of `pos[i+1]` before the read of `hash[i]`: four `SWAP`s a
   turn, the pair's included (329.0 for 317.0). `Shared::of` gives
   `ordered` no requirement for a body that keeps arrays.

The question d-2d left ("with a requirement in the shared block the
search took 170, the requirement after the join, for 167") has this
answer for the layer: the plan has `BLOCK`, then `REQUIRE 36 5 : 33`
and `REVERT 7` in it, once, and a pair's turn runs no `LT` and no
`JUMPI` it did not run in the probe.

### Measured

A turn, `tools/turn.pl` on the calls of `make inputs` (`make turn`);
the mix is the bar's.

| | even | odd | pairs | mix | bytes |
|---|---|---|---|---|---|
| solc, the loop alone | | | | 434.1 | 434 |
| the hand code (the bar) | | | | 337.4 | |
| the probe, no `throw` (d-3, proved) | 351.9 | 347.9 | 317.0 | 348.2 | 384 |
| the layer as written, first build | 375.9 | 376.9 | 329.0 | 373.5 | 416 |
| **the layer as written, now** | 363.9 | 370.9 | 317.0 | **364.2** | 410 |

The layer loses to the bar by 26.8 a turn on the mix, the probe by
10.8: the requirement is 16.0 of it. One turn by opcode
(`tools/one-turn.pl`, `make one`):

| | gas | DUP | PUSH | JUMPI | SWAP | LT | JUMP | JUMPDEST |
|---|---|---|---|---|---|---|---|---|
| the probe, even | 353 | 20 | 20 | 5 | 11 | 2 | 1 | 6 |
| the layer, even | 365 | 22 | 20 | 6 | 11 | 3 | 0 | 7 |
| the probe, pairs | 317 | 19 | 18 | 4 | 8 | 2 | 1 | 3 |
| the layer, pairs | 317 | 19 | 18 | 4 | 8 | 2 | 1 | 3 |

The requirement is `JUMPDEST DUP9 DUP6 LT PUSH2 JUMPI`, 23 gas, where
the witness is read; the even turn gives 11 of it back by a `JUMP`
the new order does without, the odd turn none (370.9 for 347.9).

The whole call, `evmrun diff` against `LayerOnly`:

| | calls | reverting | solc | the layer | |
|---|---|---|---|---|---|
| `rand.txt` | 3,000 | 0 | 10,418 | 10,483 | 1.006, **loses** (the probe: 10,114) |
| `short.txt` | 300 | 296 | 10,096 | 9,838 | 0.974 |

`evmrun cost` on both files: the model agrees, 844 on the costlier
path, a turn of the two loops 71 and 372; on `mix.txt` and the three
files of one kind it fails, no call there taking the costlier path.

All of it is measured; nothing here is an estimate.

### What d-4b has to bring

`GenArr.lean` refuses a body that asks in four places. The rules are
there (`turn_asks`, `aturn_fails`, `arevert_sound`, `alast_asked` of
`ArrLoop.lean`); what is not is the proof written for a turn that may
fail, the mutants of that path, `reqsRanOkA` in the upper check's
text, and then `layer_bytecode` with its `make tamper`.

### Nothing else moved

`make rerun` after the commits: every artifact of `tests/` and
`examples/` is rebuilt byte for byte. `make heldout` passes on the artifacts
there were, none rebuilt: `queries` 771 B and 0.387 to 0.417, `sort`
932; losing, `cm31` 1.022, one of 224 B at 1.086 and the plain
`sphincs` 1.18 to 1.74. The probe,
rebuilt by this optimizer beside its artifact: the same five files.

### The runs

None was killed or stopped, and none passed a limit. Those that ended
with an error, first: `adder lean` on the layer before the first
layout rule (exit 1, a second: the refusal above); a script of two
variants with a typing error in it (exit 1, nothing run); the first
`make layer`, at `evmrun cost` on `mix.txt` (exit 2 after 89 seconds,
the builds and both `diff`s done: the inputs were changed and `cost`
run again by hand on five files); `RefineArr` once and `ReadTest` once
before a correction each; six builds of `ArrPlain.lean` part of the
way through its proof. Not under the watch: a handful of `adder lean
--shapes 0` on the layer's graph with a print added to find the two
layout rules, seconds each, nothing measured of them; the print is
gone.

| Run | Exit | Seconds | Peak, MB | Group, MB |
|---|---|---|---|---|
| `lake build Adder.DoArr` | 0 | 4 | 439 | 487 |
| the layer's kernel read, its graph exported | 0 | 35, 7 | 1,235 | 1,262 |
| `adder lean` on the layer with one shape, four times | 0 | 2 to 5 | 288 | 292 |
| `adder lean` on the layer and two `diff`s, first build | 0 | 101 | 1,173 | 1,176 |
| the same in the source's order | 0 | 75 | 1,052 | 1,053 |
| `ArrPlain.lean`, eight builds, the last two whole | 1, then 0 | 4 to 6 | 920 | 974 |
| `RefineArr`, then it with the reader and `Export` | 1, then 0 | 3, 18 | 1,582 | 1,639 |
| `ReadTest`, twice | 1, then 0 | 24, 19 | 2,077 | 2,127 |
| `make test` | 0 | 14 | 685 | 1,209 |
| `make layer`, held out | 2 | 89 | 1,342 | 1,397 |
| the probe rebuilt | 0 | 66 | 1,542 | 1,542 |
| `make check`, two at a time | 0 | 612 | 2,872 | 7,652 |
| `make rerun`, four at a time, after the commits | 0 | 482 | 2,109 | 2,628 |
| `make heldout` | 0 | 194 | 2,685 | 4,911 |


## The layer proved and a second user (d-4b and d-5), 2026-12-12

The 410 bytes of d-4 now have a theorem. `Merkle.layer_bytecode` says
that on every `Call` those bytes give the outcome of the ordinary Lean
function, including the bytes of a revert on a short witness.
`Arr.packRuns_bytecode` says the same of the new test and its 247 bytes.
In both packages `lake build` checks a `#guard_msgs` around
`#print axioms` for exactly `[propext, Quot.sound]`.

The statements are about `Runs` in our EVM. The hash is a parameter
of `Chain`. Neither statement identifies it with Keccak-256, accounts
for gas or a real call's memory limit, or proves an equivalence to
Solidity. The first covers one layer, leaving the rest of the verifier
open. The gas goal also remains open.

### From a test in the turn to the outcome

Only `GenArr.lean` changed in the library. `Lang.lean`, `Plain.lean`,
`Evm.lean` and `Check.lean` are unchanged. The optimizer has two new
unit tests and no change to the code it runs.

- The generator reads each body's `Q` up to its `N` and writes the
  requirements of both bodies, source and copy. The top-level `Q` in
  the copy lists only the nonzero tests. `withRuns` uses map 0 in the
  facts to put each `.ran` at the corresponding source position.
  `reqsRanOkA` checks the resulting list in order, including the loop
  and its inputs. `endsOkA` checks the body's tests and revert bytes.
  A body that can fail claims no preserved array. `arr_refine_ran`
  transfers the outcome to the source. Kernels with only nonzero tests
  at the top still use `arr_refine`.
- The branch can test just the part of a guarded requirement selected
  by the path so far. At a join the generator proves a requirement
  on each incoming side with `knowsOk` before carrying it forward.
  A turn that continues or stops supplies `Held`. On normal exit
  `aran_done` supplies the proof of `Asked.ran` for `alast_asked`.
- A failing turn supplies `FailsAt` for the first failed requirement
  and `arevertOk` for the bytes on that path. The failure continuation
  of `floop_leaves` or `aloop_leaves` uses `aturn_fails`.
  `afailed_with` and `Refused.failed` identify the failure of the
  enclosing loop in the kernel's ordered requirements.

This covers a guarded test in a turn. Requirements of a called function,
a nested loop requirement in a body and `.ranIf` remain outside the
generator.

### A second user under `tests/array`

`packRuns` packs equal neighbours in pairs. It writes the hash of
each pair or singleton back into the sample array and its width into
a second array, rejects an unpaired zero, and returns the count and
the hashes of both buffers. Testing that a neighbour exists before
reading it gives the two ways into the singleton block. The two hashes
leave different scratch words. The next index advances by one or two.

`make -C tests/array check` requires `INTO` and `BLOCK` in the plan and
mutants of the `areadOk` join, `roundOwes` on a side and `addDown`.
The latter two lose the tests selecting the side and the proof that
a sum fits a word, respectively. Both packages also change the revert
bytes, put the revert on the passing path, claim the first failure on
that path (the `knowsOk` premise of `FailsAt` for `aturn_fails`), and
drop or move the required loop in `reqsRanOkA`.

| Function | Artifact checks | Mutants refused by the kernel | Command |
|---|---:|---:|---|
| Layer as written | 120 | 135 | `make -C .context/heldout/stwo/merkle layer tamper` |
| Probe without the throw | 105 | 130 | same |
| Packed runs | 89 | 129 | `make check`, in `tests/array` |

Counts by `rg -c 'decide \+kernel'` on each generated artifact and
tamper file, checked against `rg -c '^/-! Refused:'` for the mutants.
`make test` passes all 110 Rust tests. The new tests check that a
read held on its side can pass another load but stops at a store,
and that `Shared::of` preserves the order of an array read and an
independent test in the turn.

### Measured in revm

`make -C .context/heldout/stwo/merkle turn` gives execution gas per
turn. The hand mix weights the measured columns by 401, 401 and 72
over 874. The other mixes are measured on `mix.txt`.

| Code | Even | Odd | Pairs | Mix |
|---|---:|---:|---:|---:|
| Solidity loop alone | 446.9 | 431.9 | 363.0 | 434.1 |
| Hand jump | 348.1 | 335.1 | 291.0 | 337.4 |
| Probe | 351.9 | 347.9 | 317.0 | 348.2 |
| Layer as written | 363.9 | 370.9 | 317.0 | **364.2** |

The layer saves 16.1% against the Solidity loop and loses 26.8 gas
to the hand mix. Pairs cost the same as in the probe. A SHA-256
comparison before and after `make layer` found `Layer.lean` and all
six of d-4's `layer.*` artifacts unchanged.

Whole calls, mean execution gas from `evmrun diff` in `make layer`
and the array tests' `make check`. All outcomes agree.

| Input | Calls | Reverts | Solidity | Generated | Result |
|---|---:|---:|---:|---:|---|
| Layer, `rand.txt` | 3,000 | 0 | 10,418 | 10,483 | **loses** |
| Layer, `short.txt` | 300 | 296 | 10,096 | 9,838 | wins |
| Packed runs, `sort.txt` | 5,001 | 2,143 | 9,245 | 2,521 | wins |
| Packed runs, `words.txt` | 5,001 | 3,020 | 6,397 | 1,737 | wins |

`evmrun cost` agrees on both layer files (136,001 and 13,428 turns)
and on `sort.txt` for packed runs (37,285 turns, all six paths taken).
The costlier paths in the models cost 844 and 520 respectively.
The two array files each include the same overlong input.

### Regression checks and runs

`make check` passed in all 18 directories. After the artifact commit
`cae2879`, `make rerun` rebuilt the optimizer's outputs byte for byte,
including `pack-runs`. The generated `.ir` and `.plan` keep the writer's
trailing spaces on empty lists.

`make heldout` checked the six packages with a top-level Makefile
under `.context/heldout/`, using their existing artifacts. The layer
is a separate run. The ranges below are ratios of mean execution gas
to baseline across the input files from the same `evmrun diff` calls.

| Package or kernel | Ratio |
|---|---:|
| `sort` | 0.387 to 0.389 |
| `m31` | 0.438 to 0.750 |
| `cm31` | 0.609 to **1.022**, loses on `cm31.txt` |
| `queries` | 0.387 to 0.417 |
| `draw` | 0.843 |
| `imt-do` | 0.477 |
| `rpow` | **1.086**, loses |
| `sphincs-plain-row1` | **1.193 to 1.744**, loses |
| `sphincs-plain` | **1.180 to 1.726**, loses |

No run was killed or stopped. The first packed runs layout needed
the array's own size for a full-buffer hash. The second needed a
live first loop output for the `.ran` node, so the count returned is
the first state word. The first generator build had an indentation
error in the mutants. All three were corrected before `make check`.

Every run used `LEAN_NUM_THREADS=2` under the watch in
`.context/heldout/track-a/`. RSS in MiB was sampled with `ps` about
every 250 ms. The process peak includes children individually. Group
is the peak sum for the command. Combined includes other concurrent
build and verifier processes visible to the watch at each sample.
These are sampled maxima, so a shorter spike could be missed.

| Run | Exit | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|---:|
| First packed runs export and layout | 1 | 9.8 | 1659 | 1708 | 1708 |
| Second packed runs layout | 1 | 3.1 | 1657 | 1718 | 1718 |
| First `lake build Adder.GenArr` | 1 | 4.5 | 651 | 709 | 1127 |
| `lake build Adder.GenArr`, layer proof generation and `lake build Merkle.Statements` | 0 | 16.8 | 2036 | 3961 | 4397 |
| `lake build Arr.Functions`, export and `adder lean out/pack-runs.graph artifacts pack-runs` | 0 | 95.4 | 1688 | 1749 | 4358 |
| `make test` | 0 | 13.6 | 735 | 1298 | 1714 |
| Packed runs proof generation and `lake build Arr.PackArtifact` | 0 | 12.3 | 1762 | 1820 | 1820 |
| `forge build`, both packed runs `evmrun diff`s and `evmrun cost` | 0 | 1.1 | 28 | 50 | 1922 |
| `lake build Arr.Statements`, packed runs tamper generation and `lake env lean PackTamper.lean` | 0 | 8.8 | 2003 | 3350 | 5430 |
| `make layer`, SHA-256 check and `make turn` in the held-out package | 0 | 87.3 | 1374 | 1439 | 5421 |
| `make tamper` in the same package | 0 | 10.8 | 1340 | 1398 | 2629 |
| `make check CHECK_JOBS=1 LEAN_NUM_THREADS=2` | 0 | 398.2 | 2744 | 2796 | 3943 |
| `make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2` | 0 | 842.6 | 1495 | 1667 | 2151 |
| `make heldout LEAN_NUM_THREADS=2` | 0 | 33.9 | 115 | 124 | 124 |

## A stop that covers the last turn (d-6a), 2026-12-12

The unchanged layer measures **333.2 gas per turn** with the experimental
`adder lean ... --stop-only 1`. The default stays counted. Its six files
still match the proved layer byte for byte. The new bytes have no Lean
theorem yet. This stage changes only Rust and this note.

### When the counter can stay in the proof

Take the first exit to be the failure of `x < y`, possibly followed by
another exit. Both operands are state words, or the left one is zero.
For a body with a single loop site and no read of the remaining count,
`bounds::progress` tries one extra invariant over natural numbers,
`y ≤ x + r`. Here `r` is the number of turns still allowed. The bounds
file records two obligations using the existing arithmetic certificates.

* `BZ b lt` names the comparison in body `b` of the low graph. At entry
  the initial values must satisfy `y₀ ≤ x₀ + count`.
* `BP b` requires `y' + x + 1 ≤ y + x'` on a continuing turn, under
  its ordinary bounds and the assumption that the stop is false. If
  the round proof split on a test, both sides need their own `BP`.
  These are inequalities of natural numbers on the actual word values.
  A wrapping addition alone gives no lower bound.

Together they give `y' ≤ x' + (r - 1)` for positive `r`. At zero,
`x < y` contradicts the invariant. No extra word or synthetic counter
node is needed. The layer and packed runs advance an index by one or
two. The sort's shift decreases `j` under `0 < j`. A turn that computes
an index from the remaining count, as in `runMax`, keeps that count.

The layout checks a separate condition. When the first exit is taken,
every output must still be its input and every requirement must hold.
This matters when the source still has turns to spend. Otherwise the
layout falls back to a counted loop. The new plan's `HEAD 5` lists
only state slots. `GUARD` names the comparison in the kernel of words.
The entry jumps to the test below the body. The test copies its
operands, runs LT and jumps back into the body only on success.
A second exit still uses LEAVE. Neither edge carries a counter.
The gas model prices the actual head, including the final failed test,
and adjusts the credit for leaving early. The search tries the orders
of the top three slots. On the layer the plain order (`--shapes 0`)
measured 339.2 on the mix. Reordering saves two SWAPs on the even turn.

### Reproducing the measurements

Here `M=.context/heldout/stwo/merkle`, `A=.context/heldout/arrays`,
`T=tests/array`, and `D=.context/heldout/track-a/d6`. Binaries are from
`target/release`. All execution gas below is from revm, excluding
transaction intrinsic gas. The commands were run under the RSS watch.
The previous column uses each directory's stored artifacts.

* `(cd "$M/formal" && lake env lean --run Export.lean layer)` matched
  `$M/out/layer.graph` by `cmp`. The source and all six stored files
  passed `shasum -a 256 -c .context/heldout/track-a/original.sum`.
  `adder lean "$M/out/layer.graph" "$D/merkle" layer --stop-only 1`
  kept the same `.low` and `.ir`.
* `make -C "$M" turn one` produced the reference columns. For the new
  column run the same `perl tools/turn.pl <hex> baabd1ec out/<file>.txt`
  in `$M` with the absolute path to `$D/merkle/layer.hex`. The mix
  measures 2,619 intervals over three calls. The hand code has its
  own inputs and no mixed call. Its mix is an **estimate** weighted
  by 401 even, 401 odd and 72 pair turns out of 874.

| Layer turn | solc | Hand jump | d-4b | d-6a | Against hand |
|---|---:|---:|---:|---:|---|
| even-48 | 446.9 | 348.1 | 363.9 | 332.9 | wins |
| odd-48 | 431.9 | 335.1 | 370.9 | 339.9 | **loses by 4.8** |
| pairs-48 | 363.0 | 291.0 | 317.0 | 286.0 | wins |
| mix | 434.1 | ~337.4 | 364.2 | **333.2** | below the bar of 338, proof pending |

`perl tools/one-turn.pl <hex> baabd1ec out/even-48.txt 48` and the
same with `out/pairs-48.txt 24` measure one complete interval each.
These are gas contributions. The even interval differs from the mean
above because the last element has no neighbour.

| Opcode | Even before | Even after | Pair before | Pair after |
|---|---:|---:|---:|---:|
| DUP | 66 | 63 | 57 | 54 |
| PUSH | 60 | 54 | 54 | 48 |
| JUMPI | 60 | 50 | 40 | 30 |
| SWAP | 33 | 27 | 24 | 18 |
| ADD | 27 | 24 | 30 | 27 |
| ISZERO | 12 | 9 | 9 | 6 |
| KECCAK256 | 42 | 42 | 42 | 42 |
| Other instructions | 65 | 65 | 61 | 61 |
| Total | 365 | 334 | 317 | 286 |

### Whole calls and the sort

For the layer, run `evmrun diff "$M/baseline/out/LayerOnly.sol/LayerOnly.json" <hex> 2 0 baabd1ec in:<file>`
and `evmrun cost <hex> <gas> 2 0 baabd1ec in:<file>` for both versions
and both files under `$M/out`. For each array kernel use
`adder lean out/<name>.graph <dir> <name> --stop-only 1` in its package,
with `<dir>` the absolute path to `$D/array` or `$D/held`.
The two sort graphs match by `cmp`, so the new sort was built once
and used for both baselines. The stored sorts differ by one gas on
the returning calls.

The table uses the `evmrun diff` commands in each Makefile with
the existing inputs and baselines, first against `artifacts` and then
against the new directory. All returned and reverted bytes matched.
Every call matched the gas model. The explicit `evmrun cost` commands
from the same Makefiles also passed, including `path:any` for
`batchInv`. Sizes are runtime bytes. The ratio is new mean gas / solc.

| Kernel, input file | Calls / reverts | Bytes | solc gas | Mean gas | Ratio |
|---|---:|---:|---:|---:|---:|
| Merkle layer, rand | 3,000 / 0 | 410 → 353 | 10,418 | 10,483 → 9,771 | 0.938 |
| Merkle layer, short | 300 / 296 | 410 → 353 | 10,096 | 9,838 → 9,174 | 0.909 |
| sortUnique, sort | 5,001 / 1 | 487 → 433 | 34,744 | 12,673 → 11,280 | 0.325 |
| sortUnique, words | 5,001 / 1 | 487 → 433 | 28,396 | 10,101 → 9,053 | 0.319 |
| layer, words | 5,001 / 1 | 162 → 162 | 5,918 | 1,082 → 1,082 | 0.183 |
| batchInv, words | 5,001 / 1 | 495 → 495 | 45,591 | 28,984 → 28,984 | 0.636 |
| runMax, words | 5,001 / 1 | 172 → 172 | 5,134 | 1,170 → 1,170 | 0.228 |
| runMax, sort | 5,001 / 1 | 172 → 172 | 6,745 | 1,687 → 1,687 | 0.250 |
| packRuns, sort | 5,001 / 2,143 | 247 → 192 | 9,245 | 2,521 → 2,270 | 0.246 |
| packRuns, words | 5,001 / 3,020 | 247 → 192 | 6,397 | 1,737 → 1,568 | 0.245 |
| sortQueries, sort | 5,001 / 1 | 487 → 433 | 32,541 | 12,674 → 11,280 | 0.347 |
| sortQueries, words | 5,001 / 1 | 487 → 433 | 26,095 | 10,102 → 9,053 | 0.347 |
| m31BatchInv, m31 | 5,000 / 0 | 583 → 583 | 3,704 | 2,778 → 2,778 | 0.750 |
| m31BatchInv, m31-zero | 120 / 120 | 583 → 583 | 1,245 | 546 → 546 | 0.438 |
| m31BatchInv, words | 5,001 / 3,210 | 583 → 583 | 2,885 | 1,721 → 1,721 | 0.597 |
| cm31BatchInv, cm31 | 5,000 / 0 | 943 → 943 | 5,952 | 6,082 → 6,082 | **1.022 loses** |
| cm31BatchInv, cm31-zero | 120 / 120 | 943 → 943 | 1,700 | 1,036 → 1,036 | 0.609 |
| cm31BatchInv, words | 5,001 / 3,210 | 943 → 943 | 4,339 | 3,525 → 3,525 | 0.812 |
| queries, q19 | 1,500 / 0 | 771 → 717 | 59,436 | 24,798 → 22,257 | 0.374 |
| queries, q22 | 1,500 / 0 | 771 → 717 | 75,142 | 30,548 → 27,180 | 0.362 |
| queries, q31 | 1,500 / 0 | 771 → 717 | 131,166 | 50,763 → 44,351 | 0.338 |
| queries, qany | 1,000 / 0 | 771 → 717 | 76,662 | 30,375 → 26,768 | 0.349 |

For the changed codes, `evmrun diff <stored.hex> <new.hex> ... each`
with the same arguments measured 38,353 cheaper calls, 453 ties and
no increase over 38,806 comparisons, counting the two sort suites
separately. The other five codes matched by `cmp`. This comparison is
limited to the supplied calls.

For each line of `/tmp/adder-dx/sort/n19.txt` (200 calls),
`evmrun stretches <sort-unique.hex> 54ab6f1c<line> CALLDATACOPY 1 1+KECCAK256`
cuts just after the copy and just after the hash. The middle stretch
averaged **19,310** against the 21,546 bar, down from 21,984.2 on
the current stored test artifact. The full call averaged 19,502,
down from 22,176.2. In `evmrun trace <sort-unique.hex> 54ab6f1c<first-line>`,
86 intervals between consecutive executions of the shift JUMPI
cost 96 each, down from 121 (the last `turn` in each `.gas` file).
An earlier search rotating the whole state reached 19,196 on the
sort but left the layer above the bar. The reported builds all use
the same top-three search.

### Scope and validation

`make test` passed all 115 tests. New tests cover entry, progress
on both branches, possible wrap, a second loop site, a body reading
the count, a secondary exit, a changed state on exit and a requirement
that could fail there. The experiment uses the existing exported
graphs. No tracked artifacts or Lean files changed. The full
`make check`, `make rerun` and `make heldout` are deferred to d-6b.

The next step needs an induction with the remaining count only in
the proof. At zero it must rule out the taken guard. At a positive
count it must justify the identity exit, carry the progress inequality
through a successful turn and preserve secondary exits and failures.
The generator must check the evidence, including rejection of a forged
zero-turn claim by `decide +kernel`. The d-4b and d-5 theorems apply only
to the old bytes. They treat the hash as a `Chain` parameter. They do
not prove gas, resource limits, Keccak-256, equivalence to Solidity
or correctness of a whole verifier.

No run was killed or stopped. One probe used an invalid flag and
exited 101. Its corrected command passed. All commands used
`LEAN_NUM_THREADS=2`. The watch (`$D/watch.pl`, logs in `$D/runs.txt`)
sampled RSS every 250 ms. The columns give the largest single process,
the simultaneous group sum and the sum including visible concurrent
builds, in MiB. Short spikes can escape sampling. The overall maxima
including the development probes were 1,482 / 1,482 / 2,585 MiB.

| Run | Exit | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|---:|
| Invalid `adder lean --depth 16` | 101 | 0.3 | 1 | 1 | 1 |
| Corrected probe with `--swap 16 --again 0` | 0 | 27.8 | 1231 | 1231 | 1465 |
| Earlier rotating layout, layer | 0 | 58.5 | 1482 | 1482 | 2181 |
| `cargo build --release -p adder` and counter test | 0 | 13.0 | 703 | 775 | 775 |
| `lake env lean --run Export.lean layer` and `cmp` | 0 | 7.8 | 1237 | 1286 | 2585 |
| `adder lean` on the layer with `--stop-only 1` | 0 | 15.3 | 357 | 357 | 1751 |
| Default `adder lean` on the layer and six `cmp`s | 0 | 73.9 | 849 | 852 | 1880 |
| `make turn one`, new turn traces, layer `diff` and `cost`, SHA-256 | 0 | 4.2 | 33 | 48 | 814 |
| `adder lean` on the sort | 0 | 36.6 | 810 | 810 | 2582 |
| `adder lean` on packed runs | 0 | 2.5 | 8 | 8 | 531 |
| `adder lean` on queries | 0 | 62.1 | 1425 | 1425 | 2582 |
| `adder lean` on the other three array tests and `cmp` | 0 | 74.4 | 422 | 424 | 929 |
| `adder lean` on M31 and CM31 and `cmp` | 0 | 58.0 | 679 | 682 | 843 |
| `evmrun stretches` and `trace` | 0 | 1.1 | 2 | 8 | 488 |
| `evmrun diff` with `each` | 0 | 5.9 | 23 | 26 | 845 |
| `make test` | 0 | 13.1 | 702 | 1316 | 1937 |
| Array tests, stored `diff` and `cost` | 0 | 7.3 | 11 | 16 | 472 |
| Array tests, new `diff` and `cost` | 0 | 8.6 | 11 | 16 | 1863 |
| Held-out arrays, stored `diff` and `cost` | 0 | 7.1 | 11 | 16 | 1952 |
| Held-out arrays, new `diff` and `cost` | 0 | 6.7 | 11 | 16 | 994 |

## Proving the loop without its counter (d-6b), 2026-12-12

The third bar passes on the unchanged source, including its `throw`.
The **353-byte** runtime measures **333.2 gas per turn** on the mix.
`Merkle.layer_bytecode` proves the outcome of that runtime on every
call. Gas is measured separately. The optimizer now uses the first
stop test by default when the bounds and layout allow it. A build
with `--stop-only 0` keeps the counter.

### Why the shorter head suffices

* `guardOk` checks the operands and order of the LT node named by
  `GUARD`. The generator resolves the plan's word position to this
  low node. The very same node is the witness of the head's actual
  JUMPI (`aforkValOk`) and supplies the operands for both inequalities.
  The slot list on `HEAD` is a permutation of just the state slots.
* `owesLe_sound` in `Facts.lean` checks one inequality using the
  existing reasons and nonnegative sum. `gapEntry_sound` translates
  the operands to the caller and proves `y₀ ≤ x₀ + count` from BZ.
  `gapStep_sound` translates them to the next state and proves
  `y' + x + 1 ≤ y + x'` from BP. Thus `y ≤ x + (r + 1)` gives
  `y' ≤ x' + r`. All three inequalities are over natural numbers.
  In particular, progress by addition needs a no-wrap proof.
  Where the paths meet before the turn ends, the generator pairs the
  progress proof with the ordinary round proof on each side.
* `floop_stop_only` in `ArrLoop.lean` inducts on the source's remaining
  count. At zero, `guard_closed` rules out the taken edge. With turns
  left, the same fallthrough must implement a source turn. Lean's kernel
  checks `firstExitOk` on every word and array, even unused results,
  and checks each requirement under the failed comparison.
  `firstExit_sound` proves that the source stops with the input state.
  This lets the exit use the current invariant directly. The taken
  edge still admits a later LEAVE (`shift`) and a failing turn
  (`aturn_fails` in the layer and packed runs).
* The counted rule still handles a body that reads the count, including
  `runMax`. The optimizer can decline a loop. None of these decisions
  is trusted. `Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean`
  have no changes.

### Rebuilding and checking the statements

Use the paths M, A, T and the binaries defined in d-6a. Logs for this
round are under `D=.context/heldout/track-a/d6b`. The source check
`head -1 .context/heldout/track-a/original.sum | shasum -a 256 -c -`
passed. No source function changed. No artifact of a held-out package
is in the repository.

* `make -C "$M" layer turn tamper` exports the layer, builds the code,
  runs both comparisons and cost checks, generates the proofs, builds
  `Merkle.Statements` and checks both sets of mutants. For the probe,
  first run `lake env lean --run Export.lean no-throw` in its formal
  package to produce `out/no-throw.graph` in M, then
  `adder lean out/no-throw.graph artifacts no-throw` in M.
  Its `evmrun diff` on rand agreed on 3,000 calls (326 B, 9,402 gas,
  0.903 of solc). Its mix measures 317.2. It omits the witness check.
* `make -C "$T" regen` and `make -C "$T" tamper diff cost` checked all
  five functions. Only the sort and packed runs changed. With
  `adder lean tests/array/out/pack-runs.graph "$D/off" pack-runs --stop-only 0`,
  all six files matched `git show e28be91:tests/array/artifacts/<file>`
  by `cmp`.
* In A, for each of `sort queries m31 cm31`, run
  `(cd formal && lake env lean --run Export.lean "$k" > ../out/"$k".graph)`
  and `adder lean out/"$k".graph artifacts "$k"`, then `make proofs`.
  The root `make heldout LEAN_NUM_THREADS=3` checks the comparisons and costs.
* `cmp` against d-6a matched all six files of each of the ten builds
  in that measurement and the layer graph. The d-6a tables above
  therefore also identify these bytes. The `#guard_msgs` checks of
  `#print axioms` in all three packages give exactly
  `[propext, Quot.sound]` for the source statements.

`lake build Adder.FactsTest` checks the small handwritten examples.
The generated refusals below are the counts of `decide +kernel` in
the respective `*Tamper.lean` files after the two tamper targets.
They include an unrelated initial count, an unsupported progress
claim, a stalled turn on each applicable side, reversed operands,
another branch node and a word or array changed on the first exit.
For a turn that can fail they also try to discharge a requirement
on the wrong side. `packRuns` has no counted head or secondary LEAVE.
The sort still exercises both.

| Source | BZ / BP / GUARD lines in facts and plan | Mutants refused |
|---|---|---:|
| Merkle layer | 1 / 2 / 1 | 137 |
| Probe without throw | 1 / 2 / 1 | 131 |
| sortUnique | 1 / 1 / 1 | 175 |
| packRuns | 1 / 2 / 1 | 124 |
| Other array tests, layer / batchInv / runMax | counted | 106 / 111 / 122 |

### Gas, including the losses

`make -C "$M" turn one` measures the intervals in revm. Only the hand
mix is estimated, with the weights in d-6a. The 2,619 intervals in
three mixed calls are measured directly for the source and solc.

| Turn | solc | Hand jump | Proved source | Against hand |
|---|---:|---:|---:|---|
| even | 446.9 | 348.1 | 332.9 | wins |
| odd | 431.9 | 335.1 | 339.9 | **loses by 4.8** |
| pairs | 363.0 | 291.0 | 286.0 | wins |
| mix | 434.1 | ~337.4 | **333.2** | below 338 |

Whole-call means come from the `evmrun diff` commands above. Their
`evmrun cost` checks passed. Gas excludes transaction intrinsic cost.

| Source and input | Runtime bytes | solc gas | Gas | Ratio |
|---|---:|---:|---:|---:|
| Merkle layer, rand (3,000) | 353 | 10,418 | 9,771 | 0.938 |
| Merkle layer, short (300, 296 reverts) | 353 | 10,096 | 9,174 | 0.909 |
| sortUnique, sort | 433 | 34,744 | 11,280 | 0.325 |
| packRuns, sort | 192 | 9,245 | 2,270 | 0.246 |
| sortQueries, sort | 433 | 32,541 | 11,280 | 0.347 |
| queries, q19 / q22 / q31 / qany | 717 | 59,436 / 75,142 / 131,166 / 76,662 | 22,257 / 27,180 / 44,351 / 26,768 | 0.374 / 0.362 / 0.338 / 0.349 |
| m31BatchInv, m31 | 583 | 3,704 | 2,778 | 0.750 |
| cm31BatchInv, cm31 | 943 | 5,952 | 6,082 | **1.022 loses** |

Repeating the d-6a `evmrun stretches` command with
`tests/array/artifacts/sort-unique.hex` on the 200 calls of 19 words
gave **19,310** for the middle stretch (bar 21,546), 19,502 for the
whole call. The last `turn` in `sort-unique.gas` costs 96, down from
121. The model was checked against execution by `make -C "$T" cost`.

The theorems cover the source outcomes in the EVM model, including
the bytes of a revert. The hash is a parameter of `Chain`. The theorems
do not establish Keccak-256, Solidity equivalence, gas, real resource
limits or the correctness of a complete verifier.

### Final checks and RSS

No run was stopped or killed. Four development builds exited with
Lean elaboration errors while proving the comparison, the initial
bound and the identity exit. All were corrected. The first four rows
record those attempts. The watch in `$D/watch.pl` samples RSS at
250 ms intervals, so shorter peaks can escape it. `$D/runs.txt`
records the largest process, the simultaneous group sum including
descendants and the sum with concurrent builds, in MiB. The maxima
over this round were 2,632 / 5,243 / 5,561 MiB. All runs used
`LEAN_NUM_THREADS=3`.

`make test` passed 116 tests. `make check` passed all 18 directories.
After artifact commit `cd58a32`, `make rerun` reproduced every tracked
artifact byte for byte. `make heldout` passed. Summing the
`inputs agree` lines from `merkle-final.log`, `array-check.log` and
`heldout.log` gives 3,300, 40,008 and 60,826 comparisons respectively.
This counts repeated inputs in distinct comparisons. The other
held-out results from the same `evmrun diff` lines are below.

| Package | Gas relative to its baseline |
|---|---:|
| draw | 0.843 |
| imt-do | 0.477 |
| rpow | **1.086 loses** |
| sphincs-plain-row1 | **1.193 to 1.744 loses** |
| sphincs-plain | **1.180 to 1.726 loses** |

| Run | Exit | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|---:|
| First `lake build Adder.Facts` | 1 | 3.1 | 546 | 604 | 604 |
| First `lake build Adder.ArrLoop` | 1 | 2.2 | 559 | 620 | 620 |
| First identity proof | 1 | 2.0 | 563 | 620 | 620 |
| First identity proof, index membership | 1 | 1.1 | 566 | 623 | 623 |
| `lake build Adder.ArrLoop` | 0 | 3.1 | 606 | 664 | 664 |
| `lake build Adder.Gen` | 0 | 8.9 | 881 | 931 | 1428 |
| `cargo build --release --offline` | 0 | 8.9 | 740 | 777 | 1491 |
| `lake build Adder.GenArr` | 0 | 5.4 | 711 | 769 | 1839 |
| Generate and build the d-6a pack | 0 | 7.9 | 1749 | 1808 | 3984 |
| Generate and build the d-6a layer | 0 | 9.3 | 2081 | 2140 | 4060 |
| Generate and build the d-6a sort | 0 | 4.2 | 1988 | 2047 | 2920 |
| Export, build and compare the probe | 0 | 13.0 | 1098 | 1154 | 2959 |
| Export and build sort and queries in A | 0 | 106.1 | 1277 | 1333 | 4058 |
| `lake build Adder.GenArr` with identity proof | 0 | 5.3 | 739 | 802 | 802 |
| `lake build Adder.FactsTest` | 0 | 1.7 | 777 | 835 | 1122 |
| `make layer` in M | 0 | 31.4 | 1983 | 3901 | 4503 |
| `make turn one` in M | 0 | 2.0 | 33 | 43 | 2646 |
| `make tamper` in M before stalled-turn mutants | 0 | 7.0 | 1348 | 1407 | 2337 |
| `make proofs` in A | 0 | 12.7 | 1990 | 5243 | 5450 |
| `make test` | 0 | 12.5 | 702 | 1428 | 1683 |
| `lake build Adder.GenArr` with stalled-turn mutants | 0 | 6.2 | 743 | 801 | 1163 |
| `evmrun stretches` on 19 words | 0 | 0.8 | 2 | 7 | 446 |
| `make regen` in T | 0 | 136.8 | 1335 | 1394 | 5456 |
| `make layer turn tamper` in M | 0 | 29.2 | 1348 | 1405 | 2827 |
| Build M31 and CM31 in A, then `make proofs` | 0 | 70.5 | 1306 | 1364 | 5549 |
| `make tamper diff cost` in T | 0 | 27.2 | 1989 | 4876 | 5561 |
| `adder lean` with `--stop-only 0` and `cmp` | 0 | 91.6 | 1004 | 1007 | 5446 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 0 | 212.3 | 2632 | 3376 | 3376 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | 0 | 446.9 | 1345 | 1946 | 1946 |
| `make heldout LEAN_NUM_THREADS=3` | 0 | 33.6 | 115 | 124 | 124 |

## Fixed copies, affine indices and packed words (e-2a), 2026-12-12

This is the Rust experiment. `adder lean ... --simplify 1` takes a
single graph without hints, placements or alternative forms. The
default stays off. No Lean file, source fixture or stored artifact
changed. The results below are measurements on existing exports.
There is no new bytecode theorem here.

### What changes

* The copy recognizer in `arrays.rs` also accepts a literal count
  below 2^32. The count, the initial word and the length of the fresh
  array must still agree. The turn still reads at a fixed base plus
  32 times the entry it writes, without a requirement or an early
  stop. The byte length in the lowered graph is a literal. A short
  read is zero padded by the EVM.
* `bounds.rs` tries the literal upper bound of an unchanged argument
  and the literal lower bound of an array length. Both go through the
  usual entry and induction checks. An exit can pass a length to the
  next loop. For an access, work backwards from one plus the index.
  Use `addUp` and scale by the coefficient in `mulUp` in one step.
  For the count minus the remaining turns, use `subUp` and
  `turns` to subtract one from the count's ceiling. The combination
  names only existing facts. Checked arithmetic or a missing fact can
  end the attempt, leaving the ordinary search and guarded access.
* `simplify.rs` rewrites each unit before sharing. It removes identities,
  shares commuted products, shifts to double and cancels a common
  minuend in two nested word subtractions. An index keeps the literal
  factor first for the bound and copy recognizers. A product modulo
  a word with a factor of one becomes a remainder. An exact ADDMOD
  or MULMOD can consume either argument before a remainder by the
  same modulus. It can also consume `m - x` in place of
  `(x != 0) * (m - x)` under that modulus. The two differ only at
  zero, where the difference is the modulus. No reduction moves
  through a wrapping product or sum. Modulus zero is included.
* Possible one bits are overestimated from literals, shifts, masks,
  OR and the width of a literal modulus minus one. To extract a
  slice, discard one side of an OR only when no selected bit can
  come from it. Keep the truncation of a left shift and combine
  nested masks. Other readers can still use the pack. In an array
  unit, if the candidate would keep more than 16 nonliteral values
  live in source order, retry without extracting slices. This is a
  pressure heuristic. The initial unrestricted and distance-limited
  trials both failed to lay out `boxes`.

### Reproduction

Here `D=/tmp/adder-dx/e2`, `P=.context/heldout/stwo/port`,
`M=.context/heldout/stwo/merkle`, `A=.context/heldout/arrays`
and `T=tests/array`. The binaries are in `target/release`.
`cargo build --offline --release -p adder` built the optimizer.
For each name K, `cmp` checked the copy in `$D/graphs/K.graph`
against the corresponding `out/K.graph` (K is `merkle` for
`$M/out/layer.graph`). Run the following under the RSS watch with
the arguments below. OLD and NEW are paths without extensions.
The before column uses the existing bytecode in each directory.

```sh
adder lean "$D/graphs/$K.graph" "$D/current" "$K" --simplify 1
NEW="$D/current/$K"
for X in "$OLD" "$NEW"; do
  evmrun diff "$SOLC" "$X.hex" "$W" 0 "$SEL" in:"$INPUT"
done
evmrun diff "$OLD.hex" "$NEW.hex" "$W" 0 "$SEL" in:"$INPUT" each
for X in "$OLD" "$NEW"; do
  evmrun cost "$X.hex" "$X.gas" "$W" 0 "$SEL" in:"$PRIMARY" $EXTRA
done
```

* The six port graphs use `$P/out/b/K.base.hex`, `$P/out/b/K/K`
  and `$P/out/b/K.txt` with `0 0 00000000`.
* The other rows use `artifacts/K` and `out/INPUT.txt` under A, M
  or T, with the baseline paths from each Makefile. In A, use
  `BatchInvOnly` with one word and `a0ec2378` or `8e06d273` for
  cm31 or m31, and `SampleOnly` with four and `b418228a` for queries.
  In M, use `LayerOnly`, `artifacts/layer`, two and `baabd1ec`.
  The five T rows use one and respectively `54ab6f1c`, `5be0e822`,
  `b9e82f1c`, `001b1f1c`, `f9032d85` in the order below.
* Every input file gets all three comparisons. The first file per
  kernel also gets both explicit cost checks, as does short in M.
  EXTRA is empty except for `path:any` on `specs` and `batch-inv`.
  The strict trial on the old `specs` failed the path coverage
  requirement. The branches depend on the loop index, so a single
  execution cannot take the most expensive branch on every turn.
  The per-call gas comparison remains exact.

### Execution gas in revm (Osaka)

| Kernel | Input | Calls | Reverts | Bytes before → after | Mean gas before → after | solc | After / solc |
|---|---|---:|---:|---:|---:|---:|---:|
| boxes | boxes | 128 | 0 | 1986 → 1863 | 70017 → 57486 | 63639 | 0.903 |
| internalLinearK | internalLinearK | 128 | 0 | 873 → 628 | 15301 → 10270 | 7336 | 1.400 |
| foldPair | foldPair | 128 | 0 | 610 → 398 | 1241 → 848 | 715 | 1.186 |
| specs | specs | 128 | 0 | 323 → 307 | 16601 → 14529 | 24606 | 0.590 |
| denominator | denominator | 128 | 0 | 373 → 309 | 676 → 508 | 757 | 0.671 |
| bitReverse | bitReverse | 128 | 0 | 117 → 117 | 199 → 199 | 271 | 0.734 |
| cm31 | cm31 | 5000 | 0 | 943 → 899 | 6082 → 5905 | 5952 | 0.992 |
| cm31 | cm31-zero | 120 | 120 | 943 → 899 | 1036 → 1034 | 1700 | 0.608 |
| cm31 | words | 5001 | 3210 | 943 → 899 | 3525 → 3468 | 4339 | 0.799 |
| m31 | m31 | 5000 | 0 | 583 → 580 | 2778 → 2706 | 3704 | 0.731 |
| m31 | m31-zero | 120 | 120 | 583 → 580 | 546 → 546 | 1245 | 0.438 |
| m31 | words | 5001 | 3210 | 583 → 580 | 1721 → 1703 | 2885 | 0.590 |
| queries | qany | 1000 | 0 | 717 → 717 | 26768 → 26768 | 76662 | 0.349 |
| queries | q19 | 1500 | 0 | 717 → 717 | 22257 → 22257 | 59436 | 0.374 |
| queries | q22 | 1500 | 0 | 717 → 717 | 27180 → 27180 | 75142 | 0.362 |
| queries | q31 | 1500 | 0 | 717 → 717 | 44351 → 44351 | 131166 | 0.338 |
| merkle | rand | 3000 | 0 | 353 → 353 | 9771 → 9771 | 10418 | 0.938 |
| merkle | short | 300 | 296 | 353 → 353 | 9174 → 9174 | 10096 | 0.909 |
| sort-unique | sort | 5001 | 1 | 433 → 433 | 11280 → 11280 | 34744 | 0.325 |
| sort-unique | words | 5001 | 1 | 433 → 433 | 9053 → 9053 | 28396 | 0.319 |
| layer | words | 5001 | 1 | 162 → 162 | 1082 → 1082 | 5918 | 0.183 |
| batch-inv | words | 5001 | 1 | 495 → 492 | 28984 → 28894 | 45591 | 0.634 |
| run-max | words | 5001 | 1 | 172 → 172 | 1170 → 1170 | 5134 | 0.228 |
| run-max | sort | 5001 | 1 | 172 → 172 | 1687 → 1687 | 6745 | 0.250 |
| pack-runs | sort | 5001 | 2143 | 192 → 192 | 2270 → 2270 | 9245 | 0.246 |
| pack-runs | words | 5001 | 3020 | 192 → 192 | 1568 → 1568 | 6397 | 0.245 |

`evmrun diff` agreed on the result and bytes of 69,818 cases across
26 input sets, counting each case once across the three comparisons.
12,125 reverted. The `each` comparison with the previous code found
21,792 cheaper, 48,026 tied and none dearer. All 32 explicit
`evmrun cost` runs agreed on every call. The two losses against solc
are `internalLinearK` by 2,934 and `foldPair` by 133. The changes
save 12,531 on `boxes` and 177 on the main `cm31BatchInv` set,
putting them 6,153 and 47 below solc respectively. These differences
use the displayed integer means. They measure the combined changes
and do not predict savings in a whole verifier.

`cmp` found identical hex for `bitReverse`, `queries`, the held-out
Merkle layer and all of T except `batch-inv`.
`perl "$M/tools/turn.pl" "$X.hex" baabd1ec "$M/out/mix.txt"` gave
333.2 gas per turn for both builds across 2,619 turns of three calls.
The existing theorem still applies to those identical Merkle bytes.

For each of the first three rows, count the second column of
`evmrun trace "$X.hex" "00000000$(head -1 "$P/out/b/$K.txt")"`.
On that first input `boxes` went from 129 CALLDATALOADs to one,
zero CALLDATACOPYs to one and 64 LTs to zero.
`internalLinearK` went from 16 CALLDATALOADs to zero, zero
CALLDATACOPYs to one and 128 MULMODs to 64. In `foldPair` the
OR count fell from 15 to three and the MOD count from four to zero.
`grep -c '^BG 2 ' "$D/current/boxes.facts"` gives four index
certificates in the second body. `grep -c '^BG ' "$D/current/specs.facts"`
gives three across the graph.

### Verification still due

Each unit of `.rewrite` has a MAP from source node numbers to
intermediate node numbers, followed by the intermediate nodes.
Outputs, loop arguments, stops, requirements and the references to
loops that ran must follow those maps. The ordinary facts start at
this intermediate graph. Before turning the flag on by default,
the upper checker must verify those maps and the word equalities
including the bit bounds, and check the fixed copy and affine
certificates. The lower check needs the literal byte length and its
soundness proof. Tamper tests and regeneration belong to that step.
The comparisons above are finite tests. They do not prove the new
code against its Lean source, the gas model, the Solidity baseline
or the implementation of Keccak.

`make test` passed 125 Rust tests, including cases for wraparound,
zero modulus, different moduli, overlapping lanes, high bits lost
by shifts, loop references, copy stride and the last legal index.
No Lean build, `make check`, `make rerun` or `make heldout` in this
Rust-only step.

### Watch

`LEAN_NUM_THREADS=3`. The watch sampled RSS by PID and process group
with descendants every 0.1 s. Combined includes concurrent tools.
The limits were 8 GiB per process and 12 GiB in total. No kill,
stall, timeout or higher-limit retry. The nonzero exits were the
two layout attempts above (`first`, `try2`), the path coverage
check (`sample4`) and a test for combining nested masks (`unit`),
fixed before the final test. The final optimizer build was `build7`,
the graph builds `release1` and `release2`, the opcode counts
`opcounts` and the comparisons `measured`. The table comes from
`cat "$D/runs.txt"` written by `perl "$D/watch.pl" LABEL COMMAND ...`.

| Run | Exit | Seconds | Process MiB | Group MiB | Combined MiB |
|---|---:|---:|---:|---:|---:|
| `build1` | 0 | 8.2 | 743 | 813 | 813 |
| `first` | 1 | 60.5 | 1067 | 1887 | 1887 |
| `build2` | 0 | 9.5 | 768 | 838 | 3101 |
| `sample` | 0 | 2.8 | 9 | 12 | 3552 |
| `try2` | 1 | 24.1 | 1769 | 1771 | 3758 |
| `build3` | 0 | 8.6 | 766 | 837 | 1256 |
| `rest` | 0 | 85.7 | 1398 | 2920 | 3760 |
| `try3` | 0 | 23.8 | 1881 | 1883 | 1883 |
| `build4` | 0 | 7.5 | 759 | 830 | 830 |
| `sample4` | 1 | 3.1 | 9 | 12 | 989 |
| `build5` | 0 | 7.8 | 784 | 855 | 1443 |
| `arith4` | 0 | 61.7 | 1883 | 2726 | 2726 |
| `unit` | 101 | 11.4 | 789 | 860 | 3771 |
| `unit2` | 0 | 10.4 | 754 | 824 | 2295 |
| `full` | 0 | 136.5 | 1777 | 4033 | 4033 |
| `build6` | 0 | 8.8 | 786 | 857 | 857 |
| `trial` | 0 | 30.5 | 31 | 41 | 3535 |
| `build7` | 0 | 9.9 | 800 | 835 | 3807 |
| `unit3` | 0 | 9.9 | 794 | 865 | 886 |
| `bounds7` | 0 | 23.7 | 16 | 16 | 811 |
| `finalbuild` | 0 | 124.6 | 1787 | 4423 | 4423 |
| `unit4` | 0 | 9.0 | 786 | 857 | 3409 |
| `tests` | 0 | 14.7 | 770 | 1398 | 3644 |
| `opcounts` | 0 | 0.3 | 3 | 5 | 905 |
| `release1` | 0 | 101.8 | 1881 | 3750 | 4114 |
| `release2` | 0 | 98.1 | 1066 | 1071 | 4109 |
| `measured` | 0 | 32.7 | 31 | 42 | 42 |

## Checked rewrites and literal copies (e-2b), 2026-12-12

One exploratory run stopped. Forcing the e-2a rewrite on
`examples/sphincs/out/verify.graph` failed to lay out function 3 in
both initial orders. The remaining search was stopped with SIGTERM
250.2 s into the group, before five minutes (2,488 MiB process,
2,490 group, 3,897 combined). The script's final echo returned zero.
That trial produced no code. Forcing it on `tests/do/out/pow.graph`
also failed to lay out (exit 1, 712/714 MiB). Neither was a memory
kill. Both were before the default selection policy below.

### What Lean checks

`Simplify.lean` bounds the one bits of a value. A slice can pass an
OR only if the other operand contributes zero in the requested bits.
The mask follows both shifts, including the high bits truncated by a
left shift. A reduction can disappear inside ADDMOD or MULMOD only
under the same modulus. The proof handles zero modulus separately.
An identity that drops a word truncation needs a word bound.

`Rewrite.lean` compares corresponding nodes before the usual lowering.
A correspondence preserves the word, array and failure at a node.
It also preserves the first failed requirement, its data, both lists
of next values and the stop. Induction over bodies and turns then
gives equality of outcomes and outputs. A body using the extra
counter bound must get a word-sized count at every loop entry and
cannot be entered as a function. The generator rebuilds the ends
from the source, reads the proposed intermediate nodes and map from
`.rewrite` and checks at most 100 correspondences per theorem.
`Gen` and `GenArr` first prove the emitted code against that
intermediate kernel and transport the result by `Simplify.sound`.

The only addition to `Check.lean` is the literal byte count case of
`carr` for CALLDATACOPY. It checks the offset, current array, exact
multiple of 32 and length against the region. `Region.lean` applies
`ccopy_ok`. A shift of two literals already evaluates to a literal.
At a segment boundary two proved rules let the checker read that
literal as an index times 32 or an array size in bytes. The existing
instruction rules and `Lang.lean`, `Plain.lean`, `Evm.lean` are unchanged.

`--simplify 0` disables the default. Only single graphs without
placement, hints or alternative forms qualify. The word rewrite
skips residue and unsupported static operations. For words alone
it skips calls and units with over 16 choices. Where it tries a
second word layout, it keeps it only if the price improves and
neither the gas nor any corresponding path or turn rises. This
keeps both GF128 layouts, whose forced rewrites cost more. Array
graphs use the candidate directly. No general improvement in price
or layout feasibility is proved.

### Measurements

Use the e-2a paths, selectors and `evmrun` commands above with
`D=/tmp/adder-dx/e2b`, `NEW=$D/work/$K` and
`adder lean "$GRAPH" "$D/work" "$K"` without flags. GRAPH is the
matching `out` graph, including `$M/out/layer.graph` for merkle.
The port inputs and graphs were read in place. The old columns are
from before replacing the artifacts. Each new hex here except wide
and window also passed `cmp` against the e-2a candidate. Gas is
mean execution gas in revm, without transaction intrinsic gas.

| Kernel and main input | Calls | Bytes before → default | Gas before → default | solc | Default / solc |
|---|---:|---:|---:|---:|---:|
| boxes | 128 | 1,986 → 1,863 | 70,017 → 57,486 | 63,639 | 0.903 |
| internalLinearK | 128 | 873 → 628 | 15,301 → 10,270 | 7,336 | **1.400 loses** |
| foldPair | 128 | 610 → 398 | 1,241 → 848 | 715 | **1.186 loses** |
| cm31BatchInv, cm31 | 5,000 | 943 → 899 | 6,082 → 5,905 | 5,952 | 0.992 |
| m31BatchInv, m31 | 5,000 | 583 → 580 | 2,778 → 2,706 | 3,704 | 0.731 |
| batchInv, words | 5,001 | 495 → 492 | 28,984 → 28,894 | 45,591 | 0.634 |
| Merkle.layer, rand | 3,000 | 353 → 353 | 9,771 → 9,771 | 10,418 | 0.938 |
| sortUnique, sort | 5,001 | 433 → 433 | 11,280 → 11,280 | 34,744 | 0.325 |
| wide | 5,000 | 778 → 781 | 2,074 → 2,064 | 29,628 | 0.070 |
| window, new | 5,000 | 73 | 242 | 1,167 | 0.207 |

For the first eight rows, include the two extra files per inversion
in A, short in M and words for sortUnique. All 38,929 cases agreed
including 6,959 reverts. `evmrun diff ... each` gave 21,536 cheaper
and none dearer. All 18 `evmrun cost` checks agreed. For the last two
rows use `evmrun diff` on Wide.json with `2 5000 0c992426` and
Window.json with `4 5000 d37837b6`, and `evmrun cost` with 1,000
instead of 5,000, as in the two test Makefiles. Wide costs three
more bytes. All calls agreed. For the two unchanged rows, `cmp`
also matched the gas, IR, low, plan and facts files. Repeating
`perl "$M/tools/turn.pl" "$NEW.hex" baabd1ec "$M/out/mix.txt"`
gave 333.2 over 2,619 turns. Repeating d-6a's `evmrun stretches`
on 200 calls of 19 words gave 19,310 for the sort and 19,502 total.

### Proofs and negative tests

`make -C "$A" proofs`, `make -C tests/array proofs` and the wide
line of `make -C tests/straight proofs` regenerated the proofs.
The statements for both held-out inversions, batchInv, window and
wide have axiom guards for `[propext, Quot.sound]`. In D, Lean
4.33.0 imported Probes from `$P/out`. The three `SourceK.lean`
modules apply `plain_kernel` to Probe.boxes, Probe.internalLinearK
and Stwo.foldPair. `lean --run GenK.lean structured` takes the same
files as the array and straight tests. After building ArtK,
`lean CheckK.lean` checked the same guarded axioms for all three
source theorems. The first two state `Runs` with `Outcome.of` and
the pure foldPair states `Returns`. The port directory was read only.

`lake build Adder.RegionTest Adder.RefineArrTest` checks hand cases.
The new independent window fixture copies four words, hashes them,
packs two endpoints and computes a checksum from a lane. Its tamper
target requires the wrong mask, overlapping OR, wrong modulus,
literal offset and size, and both unaligned and whole-word length
errors. Counts of `Refused:` in files checked by `decide +kernel`:

| Command | Mutants refused |
|---|---|
| `make -C tests/array tamper` | sort 175, layer 106, batch 112, max 122, pack 124, window 41 |
| `make -C tests/straight tamper`, wide | 5 code and 2 facts |
| `make -C "$M" tamper` | layer 137, no-throw 131 |
| `lean --run GenK.lean tamper ... fixedCopy literalOffOk`, then `lean BadK.lean` in D | boxes 78, internalLinearK 98 |

The source theorems concern the EVM model for every call. They do
not prove Solidity equivalence, gas, real resource limits, the hash
implementation supplied by Chain, the cryptography or a whole
verifier. No whole-verifier savings are inferred.

### Stage checks and memory

All four stage commands passed. `make test` ran 126 Rust tests,
`make check` passed all 18 directories and `make rerun`, after the
artifact commit `012de4f`, reported every artifact rebuilt byte for
byte. There were no untracked or changed artifacts afterward.
`make heldout` includes A. M and the port were checked separately.
`make -C .context/heldout/sphincs-plain gas` gave 88,565 on known
answer 1, still above 58,850. The six-answer mean of 88,520 in
`make heldout` is a different statistic. The hash2 number in The bar
is the earlier measurement in `layout.md`. No whole verifier was built.

Sampled RSS in MiB at 0.1 s intervals, including descendants. The
combined column adds concurrent jobs. LEAN_NUM_THREADS was 3.
No process reached 8 GiB and no group reached 12 GiB. The two
exploratory optimizer failures are reported above. Earlier diagnostics
include proof development errors and the initial rejection of the
literal offset in window. The first row sums those runs' elapsed
times and takes the maximum in each memory column.

| Run | Exit | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|---:|
| Earlier proof and layout trials, including diagnostics | 18 of 41 failed | 265.8 | 2686 | 3574 | 5005 |
| Plain sphincs gas | 0 | 0.3 | 2 | 7 | 7 |
| Hand cases | 0 | 1.4 | 690 | 1132 | 2524 |
| Default builds of the three port and three inversion kernels | 0 | 159.4 | 1883 | 1885 | 4064 |
| Merkle and sortUnique builds | 0 | 55.3 | 1067 | 1069 | 4009 |
| Eight-kernel comparisons and costs | 0 | 22.2 | 32 | 42 | 42 |
| Sort stretches | 0 | 0.7 | 3 | 5 | 2877 |
| Wide comparisons and costs | 0 | 0.5 | 3 | 6 | 3571 |
| Final generator build and window proof and tamper | 0 | 17.5 | 1333 | 1392 | 3437 |
| Final port, CM31 and M31 builds | 0 | 120.6 | 1881 | 1883 | 5423 |
| Final wide and batchInv builds | 0 | 190.0 | 2214 | 2215 | 5005 |
| Port artifacts | 0 | 30.5 | 1917 | 1919 | 4826 |
| Port source statements | 0 | 3.4 | 1292 | 1294 | 3968 |
| Port tamper | 0 | 7.1 | 1507 | 1509 | 2846 |
| Wide proof | 0 | 6.9 | 1628 | 1685 | 4657 |
| Array proofs in T | 0 | 5.1 | 1349 | 1408 | 2093 |
| Array proofs in A | 0 | 17.8 | 2017 | 4937 | 6547 |
| Tamper in T | 0 | 21.6 | 1992 | 4867 | 6210 |
| Tamper in tests/straight | 0 | 32.3 | 1679 | 4780 | 6548 |
| Merkle proofs and tamper | 0 | 14.4 | 2066 | 4095 | 5407 |
| `make test` | 0 | 18.8 | 768 | 1415 | 4909 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 0 | 576.3 | 3050 | 7345 | 7345 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | 0 | 489.3 | 2226 | 3979 | 3979 |
| `make heldout LEAN_NUM_THREADS=3` | 0 | 164.4 | 3028 | 3106 | 3106 |

## Literal arrays through execution (e-3a), 2026-12-12

This checkpoint proves the source-to-kernel step for five functions.
All five `outcome` theorems report `[propext, Quot.sound]`. The code
after export is experimental. There is no `Runs` theorem or ROM tamper
suite for these builds. The four files `Lang.lean`, `Plain.lean`,
`Evm.lean` and `Check.lean` are unchanged.

### Representation and layout

A closed `Array Nat` such as a literal or a named definition has an
`AOp.alit` binding. The reader checks that the length fits in 32 bits
and each element fits in a word. The proof of `acomp_ok` relates the
array to the list in the existing `Kernel.Node.alit`. Bindings with
the same contents in scope share a variable. A turn rebinds an outer
literal by value, without a mutable region or another state slot.
Writes are rejected. The supported operations on these bindings are
`aget` and `alen`. An exported `alit` line holds hex words in order.

The default simplifier folds lengths and reads at literal indices.
An index too large even for the host's usize gives zero. In the
flattened graph `rom t i test` reads an immutable table. The search
uses the table length and, at an access, an upper bound from either
literal operand of AND. It also uses existing bounds on loop indices.
A test flag of zero records that the optimizer found a bound.
The flag is a proposal pending proof.

The linker packs each entry big-endian in the smallest power of two
bytes that fits every entry. It shares packed bytes across bodies and
entry points. CODECOPY reads one entry into a dedicated word after
word zero and hash scratch. MLOAD and, for narrow entries, SHR discard
any old low bytes. With a guard, LT gives a bit that multiplies the
index **before** the shift and addition and the answer **after** the
read. Even an index near the word modulus cannot wrap into the code.
An empty table needs no read. As for Pick, a zero suffix can be left
to CODECOPY's padding.

The first layout of the large turn failed at depth 17. On a ROM
layout failure of this kind the scheduler retries with local slots
and one layout. Simple counted turns may evict words to memory within
a straight stretch, reloading live values before its edge. A permutation
of reachable SWAPs restores the back edge. No spill is kept across a
turn. The final layout checks for overlap with the first array.

### Measurements

Mean execution gas from revm, excluding intrinsic gas. Both diff and
cost agreed on every call below. These are isolated functions. The
last row loses in both size and gas. No whole-verifier estimate
follows from these numbers.

| Function | Calls | Bytes Adder / solc | Gas Adder / solc | Ratio | Packed bytes before zero trimming |
|---|---:|---:|---:|---:|---:|
| tariff | 5,000 | 52 / 223 | 93 / 438 | 0.212 | 8 |
| score | 5,144 | 140 / 301 | 507 / 704 | 0.720 | 12 |
| tableMay | 256 | 1,083 / 1,204 | 121 / 541 | 0.224 | 1,024 |
| rcTable | 256 | 601 / 862 | 67 / 545 | 0.123 | 568 |
| linearPart | 130 | 4,638 / 2,635 | 99,748 / 83,181 | 1.199 | 568 |

`make -C tests/array rom`, also run by `check`, builds the first two
from `formal/Rom.lean` under that directory. It checks the axiom
lists, runs the default optimizer, inspects the IR and runs
`evmrun diff` and `evmrun cost` against the local baselines (solc
0.8.34, via IR, 500 runs, Osaka). Score adds 144 edge cases to the
5,000 random calls, including a window wrapping back to zero. Only
the rates of tariff appear in the code. Its fixed fees include an
out-of-bounds read. Score uses the same table in and outside the
loop with and without a range check. Outputs stay in `out/`.

For the last three rows the local harness lives beside the read-only
port. From the repository root with the release tools built:

```sh
export ROOT=$PWD H=$PWD/.context/heldout/stwo/e3 P=$PWD/.context/heldout/stwo/port
export LEAN_NUM_THREADS=3
sh "$H/prepare.sh"
sh "$H/probe.sh" tableMay rcTable linearPart
for k in tableMay rcTable linearPart; do
  target/release/adder lean "$H/$k.graph" "$H" "$k"
  grep '^rom ' "$H/$k.ir"
done
sh "$H/measure.sh" tableMay rcTable linearPart
perl "$H/packed.pl" tests/array/out/tariff tests/array/out/score "$H/tableMay" "$H/rcTable" "$H/linearPart"
```

The harness imports the port's built Probes, prints axioms and
exports 8, 6 and 1,382 lines respectively (`wc -l`). Solidity
adapters use the project's generator table, round constant loader
and transition evaluator (solc 0.8.36, via IR, 500 runs, Cancun).
Each accepts the same raw input as its kernel without selector
dispatch. The runner uses `diff K.base.hex K.hex 0 0 00000000 in:FILE`
and `cost K.hex K.gas 0 0 00000000 in:FILE`. The masked file exercises
every seven-bit index with all higher bits clear and set. The other
file has zero, all maximum canonical lanes and 128 deterministic
samples with separately generated words. The last kernel has seven
unchecked reads of one 142-entry literal. The packed byte check
allows for the final zero byte omitted from tableMay.

### Remaining proof work

The reader theorem does not verify constant folding, the new
`literal` and `mask` reasons, the layout or the emitted instructions.
The next step needs to check packed bytes once per table and refer
to that evidence at each lookup, including the out-of-range case.
It also needs to validate local stores and reloaded values, connect
both refinements to the source and reject tampered certificates.
Gas and agreement with Solidity are measurements.

### Regression checks and memory

`make test` passed 133 tests. All 18 directories passed `make check`.
After commit `20b0c7c`, `make rerun` reproduced the tracked artifacts
byte for byte. `make heldout` covered the six top-level held-out
Makefiles. The three probes above ran separately. The bar is unchanged.

Sampled RSS in MiB every 0.1 s by `/tmp/adder-dx/e3/watch.pl`,
with three Lean threads. Group includes descendants and combined
includes other concurrent jobs. No kill, interruption or memory retry.
The first row takes column maxima over the ten exploratory runs.
The five nonzero exits were two reader builds, one Rust build and two
failed layouts (depth 17 and then back-edge order). One short probe
finished between samples and was measured again with the full harness.

| Run | Exit | Process | Group | Combined |
|---|---:|---:|---:|---:|
| Earlier builds and diagnostics | 5 of 10 failed | 3,451 | 3,455 | 3,455 |
| Final ROM build, export, diff and cost above | 0 | 3,572 | 3,577 | 3,577 |
| `make test` | 0 | 794 | 1,403 | 1,894 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 0 | 3,004 | 9,111 | 9,111 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | 0 | 2,217 | 3,454 | 3,454 |
| `make heldout LEAN_NUM_THREADS=3` | 0 | 3,031 | 4,896 | 4,896 |

## Packed literal arrays proved (e-3b), 2026-12-12

All five runtimes of e-3a now have source theorems. Each states
`Runs cd code (.of (f ...))` for every call, with the exact inputs
of the function. Each pins `[propext, Quot.sound]` with
`#guard_msgs`. The six targets in “The bar” are unchanged.

### What is checked

* `Rewrite.lean` checks the mapped array node and the index before
  accepting a folded entry. It compares the proposed word with
  `nth` (zero past the end), or the length modulo the word modulus
  for a size. An empty literal gives zero at any index. The default
  simplifier now records that case too, so no read from an empty
  table needs an address.
* `Facts.lean` derives a lower bound on length from `aden_alit`, and
  bounds an AND by either literal operand. `within_sound` turns
  the certificate at an unchecked access into a strict bound.
* `Rom.lean` checks the image separately from the instruction stream.
  `imageOk` checks the width exponent, the end address and the number
  of entries. It advances through the code one big-endian entry at
  a time with CODECOPY's zero padding. `GenArr` emits one image theorem
  per base and links each graph node to it by equality. The same
  image serves both views of score and all seven sites in linearPart.
  `lookupOk` reads the decoded instructions and the small metadata
  record. It never traverses the image.
* `lookup_to` proves a block between two region states by `execI`.
  For a guarded access the first multiplication forces a bad index
  to zero before scaling and adding. The last multiplication clears
  the word read in that case. Otherwise the index is in range, so
  neither the scale nor the addition wraps. Only the copied bytes
  of scratch become unknown. The proof of the high bits of MLOAD
  is independent of the old bytes below them. At width 32 the shift
  is absent. Existing rules handle local word spills, reloads and
  disjointness with the arrays. No change to `Check.lean`, `Lang.lean`,
  `Plain.lean` or `Evm.lean`.

### Reproduction and results

The first two rows use `make -C tests/array regen KERNELS="tariff score"`,
then the directory's `lean`, `tamper` and `rom` targets in `make check`.
The definitions now live in `tests/array/formal/Arr/Rom.lean`. The local
harness for the other three rows runs from the repository root using
the same inputs and Solidity adapters as e-3a. The port stays read-only.

```sh
export ROOT=$PWD H=$PWD/.context/heldout/stwo/e3 P=$PWD/.context/heldout/stwo/port
export LEAN_NUM_THREADS=3
for k in tableMay rcTable linearPart; do
  sh "$H/probe.sh" "$k"
  target/release/adder lean "$H/$k.graph" "$H" "$k"
done
sh "$H/measure.sh" tableMay rcTable linearPart
for action in gen proof statement tamper; do
  sh "$H/prove.sh" "$action" tableMay rcTable linearPart
done
```

Measured runtime bytes and mean execution gas from the two harnesses'
`evmrun diff` and `cost`. All 10,786 calls agreed, including the model
price. The proof columns count `grep -c '^theorem image'`, `grep -c
'^theorem lookup'` and `grep -o 'decide +kernel' | wc -l` on each
artifact. The last column counts `grep -c '^example'` on each tamper
file. All 196 checks of rejection passed.

| Kernel | Calls | Bytes Adder / solc | Gas Adder / solc | Ratio | Images / reads | Kernel decisions | Refused |
|---|---:|---:|---:|---:|---:|---:|---:|
| tariff | 5,000 | 52 / 223 | 93 / 438 | 0.212 | 1 / 1 | 25 | 20 |
| score | 5,144 | 140 / 301 | 507 / 704 | 0.720 | 1 / 2 | 37 | 36 |
| tableMay | 256 | 1,083 / 1,204 | 121 / 541 | 0.224 | 2 / 2 | 24 | 18 |
| rcTable | 256 | 601 / 862 | 67 / 545 | 0.123 | 1 / 1 | 19 | 17 |
| linearPart | 130 | 4,638 / 2,635 | 99,748 / 83,181 | **1.199** | 1 / 7 | 187 | 105 |

The 187 decisions in linearPart occupy 173 lines. Measured separately
with `sh "$H/prove.sh" ACTION linearPart`, `proof` compiled the artifact
in 28.5 s, `statement` checked the final source theorem in 0.8 s, and
`tamper` generated and checked the mutants in 3.2 s. The tableMay
mutants include restoring a nonzero byte at the trimmed end. Other
changes include a wrong image byte, width, scratch location or memory
claim, swapped guard mode, missing bound, false mask, false literal
and wrong folded entry and length. `FactsTest.lean` also checks the two
operand orders, a short table, empty reads, address overflow and
a full-width entry with omitted low bytes.

The theorems cover the modeled EVM and these Lean functions. They say
nothing about equivalence to Solidity, the correctness of the protocol,
gas, deployment limits or a complete verifier. linearPart remains larger
and more expensive than its baseline.

### Regression checks and memory

`make test` passed 134 tests (sum of the passed counts), including the
dynamic empty lookup. All 18 directories passed `make check`. After
artifact commit `f6e7385`, `make rerun` reproduced every tracked artifact
byte for byte, including tariff and score. `make heldout` passed the six
top-level Makefiles. The three STARK probes used the separate harness
above.

Sampled RSS in MiB from `/tmp/adder-dx/e3b/watch.pl` every 0.1 s with
`LEAN_NUM_THREADS=3`. Group includes descendants, combined includes
concurrent jobs. No kills, interruptions or memory retries. The first
row gives column maxima for 24 development runs. Eight Lean diagnostics
during proof development and a misquoted grep after a successful tamper
run accounted for all nine nonzero exits. The corrected checks passed.

| Command or phase | Exit | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|---:|
| Development builds and probes | 9 nonzero | — | 2,217 | 2,220 | 4,724 |
| `make -C tests/array regen KERNELS="tariff score"` | 0 | 39.5 | 2,165 | 2,720 | 2,720 |
| STARK export, build, diff, cost and gen above | 0 | 34.3 | 3,546 | 3,551 | 4,721 |
| `prove.sh proof linearPart` | 0 | 28.5 | 2,277 | 2,280 | 2,774 |
| `prove.sh statement linearPart` | 0 | 0.8 | 1,259 | 1,262 | 1,262 |
| `prove.sh tamper linearPart` | 0 | 3.2 | 1,502 | 1,504 | 1,504 |
| `prove.sh` proof, statement and tamper for tableMay and rcTable | 0 | 7.6 | 1,401 | 1,406 | 2,173 |
| `make test` | 0 | 12.5 | 798 | 884 | 2,858 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 0 | 578.8 | 3,032 | 8,413 | 8,413 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | 0 | 486.8 | 2,205 | 3,656 | 3,656 |
| `make heldout LEAN_NUM_THREADS=3` | 0 | 173.8 | 2,998 | 4,926 | 4,926 |

## Nested range loops in bytecode (e-4b, 2026-12-12)

The array reader in [e-4a](../design/reader.md#pure-ranges-and-nested-turns-e-4a-2026-12-12)
already gave each range its own body. A turn that contains another
range now gets its own layout, as a branching turn does. The parent
keeps its live stack under the child's state. The same entry, back
edge and exit rules carry the regions through both heads. A child
may use either a count or a first test with a proof of progress. The
emitter relocates its gas model's loop tests along with the labels,
including when an arm is placed after the main code.

The bounds search instantiates the child's invariant from the
parent's facts. In `distribute`, the outer index `i` counts the
inner range. The entry proof carries the bound on `i` into the
inner turn. Both the read and the write at `j` omit a runtime test
(two `BG 1` lines in `distribute.facts`). In `scanRows` each row
counts a prefix of set bits. The first test `j < width` makes the
counter redundant (`BZ`, `BP`, `GUARD 12`). The next test leaves the
row on an empty bit. Splitting these two tests matters even when
neither proves a new array bound. A marked bit inside the prefix
reverts with byte `42` in hex. Excess width fails earlier with `43`.

A body can ask that an inner loop ran, using `Q ran:x`. The word
named by `x` may be dead while an array of the same loop is live.
The optimizer identifies a loop by its invocation, and the upper
check uses `reqsRanOkA` and `fails_ran` on the source and copy in
that frame. In the code proof, `aran_done` justifies continuing the
outer turn and `afailed_with` passes the same failure bytes to its
failure continuation. `turn_asks` connects both to `firstFailure`.
The two new tamper cases drop the requirement or blame a different
node. No change to `Lang`, `Plain`, `Evm` or `Check` was needed.

The supported failing child is unconditional, has a live result,
and is the only failure requirement in its parent turn. A parent
with this obligation keeps its counter so that an early guard
cannot skip the obligation. Conditional inner requirements, competing
failure sites in that turn, and fresh mutable allocation inside a
turn remain outside this path. The usual stack and layout limits
still apply.

### Reproduction and measurements

With `LEAN_NUM_THREADS=3`, under the watcher, from the workspace root.
The three builds use `--shapes 0 --beam 3 --again 0` to limit search.
The two tracked proofs are in `tests/array/formal/Arr`. The local
M31 probe imports the unchanged port and stays under the held-out
directory.

```sh
make -C tests/array regen SINGLE= KERNELS="distribute scan-rows"
make -C tests/array check
export ROOT=$PWD H=$PWD/.context/heldout/stwo/e4 P=$PWD/.context/heldout/stwo/port
cd "$H"
sh probe.sh externalLinearK
"$ROOT/target/release/adder" lean externalLinearK.graph . externalLinearK --shapes 0 --beam 3 --again 0
sh external.sh
for action in gen proof statement tamper; do
  sh verify-external.sh "$action" externalLinearK || exit 1
done
```

`make -C tests/array nested` and `sh external.sh` run `evmrun diff`
and `cost`. The table gives measured runtime bytes and mean execution
gas, including reverts. Every output and revert matched, and every
call matched its modeled gas. Solidity used via IR and 500 optimizer
runs, 0.8.34 Osaka for the tracked tests and 0.8.36 Cancun for the
M31 adapter. The latter reads sixteen canonical QM31 words and
returns the hash after the original external linear layer. Its inputs
include zero, maximal residues, and deterministic SHA-256 samples.

| Kernel | Calls | Reverts | Turns | Bytes Adder / solc | Gas Adder / solc | Ratio | Decisions | Mutants refused |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| distribute | 3,004 | 177 | 119,965 | 192 / 390 | 3,569 / 11,397 | 0.313 | 53 | 87 |
| scanRows | 3,123 | 2,520 | 8,376 | 248 / 438 | 528 / 1,074 | 0.492 | 87 | 123 |
| externalLinearK | 3,002 | 0 | 72,048 | 2,286 / 767 | 20,086 / 6,952 | **2.889** | 110 | 104 |

`wc -l externalLinearK.graph` gave 886. Decisions count occurrences
with `grep -o 'decide +kernel' FILE | wc -l` (110 across 96 lines in
the probe). Mutants count `grep -c '^example' FILE` in the corresponding
tamper files checked by Lean. The three `Runs` theorems
`Arr.distribute_bytecode`, `Arr.scanRows_bytecode` and
`Probe.externalLinearK_bytecode` each guard exactly
`[propext, Quot.sound]`. They relate modeled EVM outcomes to the
Lean functions for all calls. Solidity equivalence and gas are
sampled. The theorems do not establish ABI dispatch, cryptographic
or protocol soundness, or a complete verifier. The M31 layer loses
on both gas and size. None of the three new verifier targets has
been built in this step.

### Regression checks and memory

All four gates exited 0. `make test` passed 136 tests (sum of
`test result` counts), including two nested layout tests. All 18
directories passed `make check` (`grep -c 'check passed'`).
After commit `807eea1`, `make rerun` reproduced the artifacts.
The 483 hashes from `git ls-files '*/artifacts/*' | git hash-object --stdin-paths`
matched the second column of `git ls-files -s '*/artifacts/*'`.
The generated `.ir` and `.plan` files keep the emitter's trailing
space after an empty list delimiter. The held-out gate used
`HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`
to keep the other track's work separate. All six passed.

RSS in MiB from `/tmp/adder-dx/e4b/runs.txt`, sampled at 100 ms
by `watch.pl` with `LEAN_NUM_THREADS=3`. The group includes child
processes. Combined adds other observed compiler and runner jobs.
No memory kills, interruptions or retries. Development had three
nonzero exits, two Lean elaboration failures and an initial refusal
of the dead word projection in scanRows. All three were resolved.
The first row gives column maxima over the first 20 runs.

| Command or phase | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|
| Development, including nested tests | — | 1,922 | 1,926 | 10,388 |
| externalLinearK export, layout, diff, cost and gen | 17.4 | 1,817 | 1,822 | 2,950 |
| `sh verify-external.sh proof externalLinearK` | 14.5 | 1,913 | 1,916 | 3,307 |
| externalLinearK statement and tamper | 7.6 | 1,535 | 1,540 | 1,540 |
| `make test` | 13.0 | 774 | 1,373 | 1,373 |
| `make check CHECK_JOBS=1 LEAN_NUM_THREADS=3` | 442.9 | 2,864 | 4,853 | 4,853 |
| `make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=3` | 902.0 | 2,205 | 2,952 | 4,460 |
| `make heldout LEAN_NUM_THREADS=3` with the list above | 52.0 | 1,993 | 5,149 | 5,149 |

## First 128-bit Reader comparison (e-5a, 2026-12-12)

The [Reader changes](../design/reader.md#early-returns-intervals-and-array-construction-e-5a-2026-12-12)
are independent of the verifier. The following local comparison uses
the v2 Fr255 and Goldilocks3 ports without editing them. From
`.context/heldout/stark128/e5a`, under the watcher, run the same
selection on `14a7f6b` and this revision after building `Adder.Read`.

```sh
names="drawK drawNonZeroK drawOodsK verifyK entry powK minK maxK constructorK sortK literalK queriesK selectorsK deepK oodsK canonicalK checkedK poseidonK merkleK"
sh batch.sh after $names >after.txt
awk '$3=="OK" {print $1,$2,$4-1}' after.txt
grep -lF 'depends on axioms: [propext, Quot.sound]' after/*.log | wc -l
```

The local script takes the available probe wrappers from each
`out/probes`, adds `#print axioms` for the outcome and runs
`lean --run` on each copy. The baseline used `before` and the
default equation deadline of 120 s. The final run sets
`adder.kernelSeconds` to 4 per equation after an intermediate
memory stop. A timeout is inconclusive. Each number in the last
two columns is a graph line count excluding the axiom report.
Every exported outcome has exactly the two axioms above. The batch
continues on individual errors. Across the 36 cases, 2 exported
before and 22 after. Of the 14 remaining, 13 reached a different
diagnostic. A dash means no wrapper in that suite.

| Probe | First result on 14a7f6b (Fr / G3 where different) | Fr255 v2 | Goldilocks3 |
|---|---|---:|---:|
| drawK | Option | 56 | 74 |
| drawNonZeroK | Option | 56 | 74 |
| drawOodsK | Option | 100 | equation timeout |
| verifyK | Option | dataBytes | dataBytes |
| entry | Nat.succ | dataBytes | dataBytes |
| powK | PUnit.unit | 17 | 17 |
| minK | Nat.succ | 5 | 5 |
| maxK | Nat.succ | 41 | 42 |
| constructorK | Nat.succ | 120 | 121 |
| sortK | Nat.rec | Ap.checked | Ap.checked |
| literalK | runtime literal | 27 | 83 |
| queriesK | Decidable.rec | 67 | 67 |
| selectorsK | read-only / — | Ap.checked | — |
| deepK | closed evaluation / read-only | closed evaluation | Ap.checked |
| oodsK | read-only / runtime literal | Ap.checked | Ap.checked |
| canonicalK | — / Nat.succ | — | 23 |
| checkedK | link mismatch / Nat.succ | 6 | 26 |
| poseidonK | nested product / link mismatch | equation timeout | equation timeout |
| merkleK | 161 / 156 | 161 | 161 |

The remaining closed term is `omegaForLogSize.counted 21`.
An `Ap.checked` refusal means reification succeeded but the existing
array compiler did not accept the result. Both entry points and both
verify wrappers hit a word prefix followed by a calldata slice.
The G3 Merkle graph now allocates two fresh zero arrays in place
of one shared literal. The Fr255 Merkle graph is byte-identical
(`cmp initial.graph merkle.graph`).

`sh merkle.sh` checks `Probe.merkleK.outcome`, exports the graph
and runs `adder lean merkle.graph . merkle --shapes 0 --beam 3 --again 0`.
The optimizer reports 46 nodes and 48 in the lowered copy. Operation
25 needs a value 17 deep on a stack of 20. The alternate arrangement
exceeds its work limit. On the same graph, adding `--swap 16` with
or without `--stop-only 0` exposes another refusal, a turn exit
needs a value before it is computed. No bytecode, `Runs` theorem,
tamper result or `evmrun diff` or `cost` measurement followed.
The 332,836 gas attributed to Merkle32 by Track B is a segment of
the v2 Solidity run (`make -C .context/heldout/stark128 gas`),
31.5% of 1,057,449 rounded. It gives no estimate of Adder gas.

### Verification and memory

An intermediate build stopped in Fr255 `poseidonK` at the per-process
limit. The revised Reader retried that probe once as part of the
final batch with the shorter deadline and the same memory limit.
Both `poseidonK` probes and G3 `drawOodsK` exceeded the 4 s equation
deadline. A diagnostic G3 draw also exceeded 9 s. These are
Reader deadlines, distinct from the watcher's memory stop.

The local command prefix was
`LEAN_NUM_THREADS=3 WATCH_KB=8388608 perl /tmp/adder-dx/e5a/watch.pl LABEL`.
Each peak is sampled RSS in MiB. The group includes descendants,
and the combined column includes concurrent jobs seen by the watcher.
The local `runs.txt` records timings in seconds. The row for the
first Merkle attempt and its two variants used the baseline graph.

| Command or label | Result | s | Process | Group | Combined |
|---|---|---:|---:|---:|---:|
| `b3`, intermediate `sh batch.sh b3 drawK poseidonK …` | killed, 143 | 32.7 | 8,194 | 8,197 | 9,622 |
| `ext`, `lean --run Ext.lean` | timeout, 1 | 17.6 | 4,151 | 4,153 | 4,153 |
| `sh batch.sh before $names` | 2 exports | 31.6 | 1,466 | 1,468 | 1,468 |
| `sh batch.sh after $names` | 22 exports | 57.2 | 2,700 | 2,704 | 2,704 |
| `sh merkle.sh`, baseline | layout refused | 11.0 | 1,468 | 1,470 | 1,470 |
| `adder lean` above with `--swap 16` | layout refused | 3.6 | 694 | 694 | 694 |
| same with `--stop-only 0` | layout refused | 3.6 | 719 | 719 | 719 |
| `sh merkle.sh`, final | layout refused | 4.2 | 1,400 | 1,402 | 1,402 |
| `cd formal && lake build Adder.ReadTest` | passed | 21.7 | 2,188 | 2,262 | 2,262 |
| `make test` | 136 passed | 4.1 | 111 | 197 | 1,562 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 18 directories passed | 569.6 | 3,023 | 9,021 | 9,021 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` after `41fffdb` | byte-identical | 499.0 | 2,207 | 3,456 | 3,456 |
| `make heldout LEAN_NUM_THREADS=3` with the list below | passed | 174.0 | 3,000 | 4,930 | 4,930 |

The held-out run set
`HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`.
The adjacent `stark128` Makefile has no `check` target. Its probes
were measured separately above. Summing fields 1 and 4 of lines
containing `inputs agree` in the held-out log gives 60,826 matching
calls including 10,809 reverts. The following are measured ratios
from those `evmrun diff` calls, plus the separate tracked SPHINCS
caller comparison in `target/check/examples-sphincs.log`. The
caller run uses a layered assembly baseline and includes call
overhead. The plain row in The bar has its own corpus.

| Command | Corpus | Adder / baseline execution gas |
|---|---|---:|
| `make heldout` | sortQueries | 0.347 |
| same | m31BatchInv | 0.438–0.731 |
| same | cm31BatchInv | 0.608–0.992 |
| same | queries | 0.338–0.374 |
| same | draw | 0.843 |
| same | imt-do | 0.477 |
| same | rpow | **1.086** |
| same | sphincs-plain-row1 | **1.193–1.744** |
| same | sphincs-plain | **1.180–1.726** |
| `make check` | sphincs callers, known through changed | **1.025–1.466** (changed 85,192 / 59,570) |

## Calldata slices and loop bounds (e-5b-1, 2026-12-12)

The Reader proves the source outcome through the exported kernel.
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` are unchanged.
A `keccakBytes` of `dataBytes cd off len` or `bytesAt cd.data off len`
has one `Part.data`. It may be preceded by `wordBytes x`. The Reader
requires the same call and proves that normalizing each byte modulo
256 preserves the list, including its word prefix. The array graph
line is `hdata off len [x]`, with node indices throughout.

### Which bounds hold

`hiBelow` tests a strict bound of **2^256**. This matters for
`Array.size`, since the kernel's `alen` takes the length modulo that
number, and for the subtraction that computes a loop index.
`ATied` gives this size bound even for array parameters. A separate
layout check in `src/arrays.rs` requires **2^32** for allocated
lengths. A word bound alone cannot discharge that check. In
particular, `wsub 0 1` is the largest word. No smaller bound on
the left operand survives arbitrary subtraction.

* Both arms of an array join inherit the incoming bounds. Only
  unconditional requirements can strengthen them. A mask and
  ordinary Nat minimum take the tighter of their known bounds.
  The Reader keeps the special minimum of the remaining turns and
  the count. Other minima use a comparison and choice. Left shifts
  have a word bound, and ternary modular operations are bounded by
  their modulus, including zero.
* `fitLoop` checks every initial word and `Ap.fits` checks the
  transfer from word-sized state through a full turn. It checks
  both branches at a join, ignores fresh results of nested loops
  and calls, and keeps earlier bindings. If the check fails, no
  extra bound is assumed. `fits_ok` proves the transfer for a
  successful continuation. `loop_runs` carries the invariant through
  zero turns, iteration and break. The outer continuation learns
  the same bounds. No new requirement is imposed on an input.
* `cd formal && lake build Adder.ReadTest` checks `sizes`,
  `countedSize`, `halves` and `blocks` with axiom reports
  `[propext, Quot.sound]`. These exercise allocation by size, a
  masked wrapped subtraction under a minimum, a conditional loop
  result, a changing inner count, and both spellings of the slice.

### Execution checkpoint

The optimizer reserves the tail after all array allocations, even
ones that must still read as zero later. A future variable size must
already be available. A body that uses this tail passes its address
as one invariant argument after the array lengths, including through
nested bodies. The stack scheduler sees a single operation. Within it,
a prefix uses MSTORE, CALLDATACOPY writes exactly the requested bytes,
and KECCAK256 consumes the same interval with the prefix included.
The gas file marks both copy and hash for per-word charges and tracks
memory growth. For a prefix, the length must leave space to add 32
without wrapping. The layout recognizes literals, constant masks,
positive fixed right shifts and direct main-body upper requirements.

Run `make -C tests/array slices` under the watcher. This target builds
the two sources and guarded axiom reports, exports the graphs, runs
`adder lean` into ignored `out/`, then compares against solc and the
cost model. Its two `evmrun diff` and two `evmrun cost` commands
each use 3,000 generated inputs and 1,152 fixed cases. The latter
cross lengths 0 through 127 with nine offsets including the largest
word, testing unaligned windows, zero padding and a wrapping second
offset. `tagged` retains the first digest in a live array across the
second hash.

| Kernel | Matching calls | Adder / solc B | Mean execution gas, Adder / solc | Ratio | Model |
|---|---:|---:|---:|---:|---|
| digest | 4,152 | 22 / 190 | 105 / 508 | 0.207 | exact |
| tagged | 4,152 | 134 / 319 | 509 / 1,401 | 0.364 | exact, 8,304 turns |

Neither corpus reverts. The gas and bytecode rows are measurements.
There is no new `Runs` theorem or slice tamper suite at this checkpoint.
The region checker for an array copy currently expects whole entries
in an array region. The slice needs a separate proof of a temporary
byte interval beyond the regions, the prefix and length arithmetic,
and preservation of that address across body boundaries. The existing
`check` and `rerun` targets still cover the earlier artifact set.

### 128-bit probes

In `.context/heldout/stark128/e5b`, use the following local commands
under the watcher with `Adder.Read` built on `b5c3ba1` for `before`
and on this revision for `after`. The script copies each available
wrapper, sets a four-second per-equation deadline, prints the outcome
axioms and runs Lean's export. A batch continues after individual errors.

```sh
names="mixK baseTreeK extTreeK friK sortK selectorsK oodsK deepK batchInvK batchFixedK cosetsK foldK tablesK verifyK entry"
sh batch.sh before $names >before.txt
sh batch.sh after $names >after.txt
awk '$3=="OK" {print $1,$2,$4-1}' after.txt
grep -lF 'depends on axioms: [propext, Quot.sound]' after/*.log | wc -l
sh eight.sh eight batchFixedK oodsK tablesK >eight.txt
sh trees.sh
```

The 27 available probes went from zero exports to 11, each with
`[propext, Quot.sound]`. Numbers are exported graph lines excluding
the axiom line. A dash means no such wrapper. The before column gives
Fr255 / Goldilocks3 where they differ. “Check” means `Ap.checked`.

| Probe | Before | Fr255 v2 | Goldilocks3 |
|---|---|---:|---:|
| mixK | dataBytes | 5 | 5 |
| baseTreeK | — / dataBytes | — | 218 |
| extTreeK | — / dataBytes | — | 236 |
| friK | loop allocation / dataBytes | loop allocation | loop allocation |
| sortK | check | 140 | 140 |
| selectorsK | check / — | check | — |
| oodsK | check | check | timeout |
| deepK | closed evaluation / check | closed evaluation | loopId link |
| batchInvK | check | check | 458 |
| batchFixedK | check | check | timeout |
| cosetsK | check | 94 | 94 |
| foldK | check | 171 | 356 |
| tablesK | check | loop link | timeout |
| verifyK | dataBytes | closed evaluation | loop allocation |
| entry | dataBytes | loop allocation | loop allocation |

All three timeouts also exceeded eight seconds per equation in
`eight.sh`. The Fr255 closed term is `omegaForLogSize.counted 21`.
The four remaining Fr255 check failures share the batch inversion
branch. Inspection of the reified bodies (`sh why.sh` and
`view-fr-batchInvK.lean`) shows a new allocation and a loop that
can raise inside the nonempty side of an early return. Branch-local
allocation and guarded `ran` remain unsupported. The two link errors
compare different pure loops. No full verifier has been built.

As an additional layout diagnostic, `trees.sh` uses
`adder lean out/$id.graph out $id --shapes 0 --beam 3 --again 0`.
The two Goldilocks3 trees stop at the separate allocation check
for derived lengths (`alen` and six times `alen`). The standalone
Fr255 `mixK` exposes an unrestricted length, so its prefixed addition
is refused. These are export successes only.

### Regression measurements for 06a34a1

No watcher killed a process. The three equation timeouts above
occurred inside Lean. The batch scripts report individual failures
in their local logs. The watcher prefix was
`LEAN_NUM_THREADS=3 WATCH_KB=8388608 perl /tmp/adder-dx/e5b/watch.pl LABEL`.
Peaks in MiB are sampled every 0.1 s for one process, its job
including descendants and the combined concurrent jobs. Intermediate
compile errors were corrected before the gates.

| Watched command | Result | Seconds | Process | Group | Combined |
|---|---|---:|---:|---:|---:|
| `sh eight.sh eight batchFixedK oodsK tablesK` | 3 timeouts | 60.0 | 4,103 | 4,106 | 4,497 |
| `sh batch.sh before $names` | 0 exports | 26.9 | 1,385 | 1,390 | 1,390 |
| `sh batch.sh after $names` | 11 exports | 62.7 | 2,610 | 2,615 | 3,728 |
| `sh trees.sh` | 3 layout refusals | 7.7 | 16 | 18 | 4,339 |
| `cd formal && lake build Adder.ReadTest` | passed | 27.7 | 2,190 | 2,274 | 2,274 |
| `make -C tests/array slices` | passed | 47.6 | 1,274 | 1,337 | 4,333 |
| `make test` | 138 passed | 12.8 | 806 | 848 | 4,594 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 18 directories passed | 575.5 | 3,022 | 8,969 | 8,969 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` after commit | byte-identical | 507.5 | 2,207 | 3,452 | 3,452 |
| `make heldout LEAN_NUM_THREADS=3` with the list below | passed | 168.2 | 2,997 | 4,973 | 4,973 |

The held-out command used
`HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`.
The sibling `stark128` Makefile provides no `check` target. Its
wrappers were run separately. Summing fields 1 and 4 on the
`inputs agree` lines of the held-out log gives 60,826 calls and
10,809 reverts. The following ratios include losses. The caller
test includes the call overhead and has a separate baseline from
the plain SPHINCS row of The bar.

| Command | Corpus | Adder / baseline execution gas |
|---|---|---:|
| `make -C tests/array slices` | digest / tagged | 0.207 / 0.364 |
| `make heldout` | sortQueries | 0.347 |
| same | m31BatchInv | 0.438–0.731 |
| same | cm31BatchInv | 0.608–0.992 |
| same | queries | 0.338–0.374 |
| same | draw / imt-do | 0.843 / 0.477 |
| same | rpow | **1.086** |
| same | sphincs-plain-row1 | **1.193–1.744** |
| same | sphincs-plain | **1.180–1.726** |
| `make check` | SPHINCS callers, known through changed | **1.025–1.466** |

## Calldata slice proofs (e-5b-2, 2026-12-12)

`bc6da81` checks both calldata hash layouts. The source theorems
`Arr.digest_bytecode` and `Arr.tagged_bytecode` in
`tests/array/formal/Arr/Statements.lean` quantify over every call.
Both axiom reports are guarded at `[propext, Quot.sound]`.
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` are unchanged.

### Scratch memory and byte equality

`Slice.lean` uses `Rom.Block` and `Back`. The generator splits a
straight stretch at the hash witness, and the checker matches the
instructions at that program counter. The bare block takes the
offset, scratch base and length. The tagged block also takes a word
and writes it with MSTORE. CALLDATACOPY starts immediately after
that prefix. The proof reads back the copied bytes one by one from
the model's `copyData`, including when the offset is the largest
word. It joins the prefix and slice with `bytesAt_add`. KECCAK256
thus consumes exactly the bytes in the corresponding `hashOf` node.

There are two separate additions in the tagged block. The base plus
32 fits by the region layout. The length plus 32 must fit by a
literal, a mask on either side, a positive literal right shift of a
known word, or an actual upper comparison on the taken path.
`GenArr` supplies the shifted operand bound for calldata words and
calldata size. A comparison somewhere else in the graph is insufficient.
A bare slice needs no prefix bound.

A memory view with every allocation present takes an extra oldest
segment, `Slice.reserve`. This forgets the unused tail up to twice
the word modulus without losing any live tag. It prevents a later
fresh allocation from assuming that scratch still contains zeros.
The base must be the end of the last region, or the fixed low limit
when there are no regions. Each visible literal word and byte range
lies below it, as does each region. The memory proof preserves their
tags and contents, including word zero. Above the reserved interval
memory is unchanged because both base and byte length fit a word.
This argument uses natural-number memory addresses in the EVM model.
A body receives its optional scratch address after the lengths.
The layout marks a shift used to form that address as a size even
when the shift was already used by a bulk copy.

### Measurements and exact scope

`make -C tests/array check` now includes `slices` and `tamper` with
the two regular, tracked artifacts. The corpora are the same as in
e-5b-1. For the last two rows, run `bash prove2.sh` and
`bash measure2.sh` in the local `.context/heldout/stark128/e5b`
directory. These use the Fr255 v2 modules from `v2/out`. Count
mutants with `grep -c '^/-! Refused:'` on the corresponding
`*Tamper.lean` files. The gas columns are measured means from
`evmrun diff`. Each `evmrun cost` matched every execution in its row.
No call in these four corpora reverted.

| Command | Kernel | Calls | Adder / solc B | Adder / solc gas | Ratio | Rejected |
|---|---|---:|---:|---:|---:|---:|
| `make -C tests/array slices` | digest | 4,152 | 22 / 190 | 105 / 508 | 0.207 | 12/12 |
| same | tagged | 4,152 | 134 / 319 | 509 / 1,401 | 0.364 | 79/79 |
| `bash measure2.sh` | Fr255 sortK | 3,100 | 499 / 460 | 21,903 / 36,827 | 0.595 | 146/146 |
| same | Fr255 cosetsK | 3,600 | 311 / 164 | 6,444 / 1,861 | **3.462** | 124/124 |

The slice mutants include a different offset, length, scratch at
zero, scratch in a live array and a different prefix. Each refusal
uses `decide +kernel`. A separate local test (`. ./env.sh && bash
extra.sh`) proves three consecutive tagged hashes past a dynamically
sized array, using a checked length, 48 bytes and a shifted word.
An earlier run also checked a zero literal length.

The held-out controls use independent Solidity 0.8.34 functions
with via-IR, 500 runs and Osaka. Each returns just the count and first
entry, as the probe does. The Solidity coset scan can compute both
in one pass without building an output array. The Lean program counts
and then builds it. The inputs include 3,000 generated calls per
kernel and 100 directed sequences, with six shift choices per sequence
for cosets. The cost check uses `path:any`. One of eight sort paths
was unobserved.

`bash direct2.sh` records the current refusals of the unmodified
graphs with `adder lean out/$id.graph direct $id --shapes 0 --beam 3
--again 0`. The 140-line sort graph captures a length through the
same array that it updates. The 94-line coset graph allocates from
a loop result without a layout certificate below 2^32. The direct
Goldilocks3 baseTreeK and batchInvK graphs also fail that allocation
check. A temporary layout experiment allowing derived lengths
reached operation 25 of baseTreeK, which needs a value 18 deep in
a stack of 22. The unrestricted swap search exceeded its work limit.
The experiment is excluded from the compiler and measurements.

For the two Fr255 results, `Fixed.lean` makes the 17-entry size
explicit, seeds zero by subtracting the first word from itself to
retain the load dependency, and checks the count before allocation.
`Equal.lean` proves that loading, sorting and filling preserve the
required sizes and counting advances at most once per turn. The
check cannot fail. The two equations then transport the generated
proofs to **the original** `Probe.sortK` and `Probe.cosetsK`.
`Statements.lean` checks both `Runs` axiom reports against
`[propext, Quot.sound]`. This specialization is local. Neither
Fr255 control exercises a slice. No direct Goldilocks3 tree or full
verifier proof follows. The theorems concern modeled execution with
a parameterized hash. They give no gas or physical memory guarantee,
Solidity equivalence proof, or protocol soundness result.

### Regression measurements for bc6da81

All runs used `LEAN_NUM_THREADS=3 WATCH_KB=8388608 perl
/tmp/adder-dx/e5b2/watch.pl LABEL` before the command. RSS figures
are sampled every 0.1 seconds in MiB. No watcher kill or timeout
occurred. The direct layout refusals above are compiler diagnostics.
The four regression commands ran sequentially. The rerun followed
the artifact commit.

| Command | Outcome | Seconds | Process | Group | Combined |
|---|---|---:|---:|---:|---:|
| `make test` | 138 passed | 11.1 | 801 | 887 | 1,101 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 18 directories passed | 230.1 | 2,840 | 3,255 | 3,255 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical | 504.7 | 2,209 | 3,679 | 3,679 |
| `make heldout LEAN_NUM_THREADS=3` | 6 directories passed | 34.0 | 116 | 125 | 125 |
| `bash direct2.sh` | 4 refusals | 3.8 | 14 | 21 | 2,724 |
| `bash prove2.sh` | both source proofs and tamper passed | 28.5 | 1,546 | 1,552 | 1,552 |
| `bash measure2.sh` | both comparisons and costs passed | 2.6 | 10 | 19 | 19 |
| `. ./env.sh && bash extra.sh` | dynamic base and three lengths passed | 3.6 | 1,448 | 1,454 | 1,878 |

The array check rejected 1,037 mutants across the suite
(`grep -h '^/-! Refused:' tests/array/formal/*Tamper.lean | wc -l`).
The held-out gate used the same explicit `HELDOUT` list as e-5b-1
because `stark128` has no `check` target. Summing columns 1 and 4
of its `inputs agree` lines gives 60,826 matches with 10,809 reverts.
Its measured ratios reproduced the e-5b-1 table, including losses
on rpow (1.086), SPHINCS row 1 (1.193–1.744) and plain SPHINCS
(1.180–1.726).

## Length aliases, derived sizes and local spills (e-5c-1)

The unmodified Fr255 v2 Merkle graph now builds. Its standalone
execution costs more than the Solidity tree. A smaller unrelated
nested loop has a checked bytecode theorem. The original tree still
stops in proof generation before the nested loop.

### Layout

* `used` in `src/arrays.rs` records inspection of elements separately
  from writes. The summary follows counted loops. A second parameter
  may carry an old length through an update because every turn
  preserves the length. A second writer or a read of the old elements
  still fails. A returned alias does not renew permission to read
  those elements. Calls and choices remain conservative.
* `allocation_bounds` keeps an inclusive upper bound in a checked
  `u32`. It follows lengths across updates and counted loops, constant
  masks, choices, guarded range differences, sums and products. For
  a word that starts at most at b and grows by at most d on either
  side of a turn, at most n turns give b + n*d. Unknown or overflowing
  bounds cannot justify an allocation. These are optimizer decisions.
  The generator still needs an independent proof for each region.
* The array scheduler retries after a stack reach or rearrangement
  failure. It first tries a 16-word window, then 13 for more operand
  space. ROM keeps its 13-word retry. A nested turn leaves the
  unreferenced prefix of the outer frame alone. Each straight segment
  reloads its survivors before a control transfer. Under a pending
  branch test the reload is `MLOAD SWAP1`, so `JUMPI` sees the test.
  Loop entry with hidden operands and switch dispatch disable spills.
  A stop can keep the incoming array when both address and value of
  a masked store are known zero. Nested pieces report the greatest
  scratch end to `emit_arrays`, which checks the first array starts
  beyond it. No spill has to remain valid across a join. The retry
  excludes separate functions and `Pick`.

### Measurements

The first two rows come from `make -C tests/array workspace` inside
`make check`. In local `.context/heldout/stark128/e5c`, `bash verify.sh`
runs `bash direct.sh v2-merkleK goldilocks3-baseTreeK v2-sortK v2-cosetsK
goldilocks3-extTreeK goldilocks3-batchInvK`. Each export from the
original probe must compare byte for byte with its e-5a or e-5b graph.
It uses `adder lean out/$id.graph out $id --shapes 0 --beam 3 --again 0
--swap 6` and tries `GenArr` for each layout. The script checks the
number built and preserves the refusal messages in `out/direct.log`.
It then runs `node trees.mjs`, `node cases.mjs`, `bash measure.sh
v2-merkleK goldilocks3-baseTreeK goldilocks3-extTreeK` and
`bash measure2.sh`. Both measurement scripts run `evmrun diff` and
`evmrun cost ... path:any`. Gas is mean execution gas in revm. No
extrapolation to the verifier or to its aggregate Merkle profile
is warranted.

| Kernel | Calls | Adder / solc B | Adder / solc gas | Ratio |
|---|---:|---:|---:|---:|
| oddTotals | 1,000 | 335 / 545 | 3,032 / 5,821 | 0.521 |
| filterPair | 1,064 | 879 / 684 | 25,951 / 26,031 | 0.997 |
| Fr255 merkleK | 24 | 701 / 814 | 77,428 / 40,550 | **1.909** |
| same, revert | 96 | 701 / 814 | 76,507 / 40,045 | **1.911** |
| Goldilocks3 baseTreeK | 24 | 1,165 / 1,118 | 149,077 / 66,449 | **2.243** |
| same, revert | 144 | 1,165 / 1,118 | 77,503 / 38,061 | **2.036** |
| Goldilocks3 extTreeK | 24 | 1,222 / 1,163 | 164,545 / 78,476 | **2.097** |
| same, revert | 144 | 1,222 / 1,163 | 87,728 / 48,023 | **1.827** |
| Fr255 sortK | 3,100 | 510 / 460 | 22,971 / 36,827 | 0.624 |
| Fr255 cosetsK | 3,600 | 287 / 164 | 6,895 / 1,861 | **3.705** |
| Goldilocks3 batchInvK | no layout | — | — | — |

The comparisons agree on all 9,220 calls including the bytes of 384
reverts. The gas model matched every call. The trees use solc 0.8.36
via IR, 500 runs, Cancun. A fallback copies the same 17 inputs and
calls `verifyBatchFromHashes` or the base or extension tree function.
Only the in-memory Solidity input changes the latter functions from
private to internal. The generated cases mix consecutive, strided
and seeded queries with matching witnesses at heights 5, 12, 21 and
27 for Fr255 and 21 for Goldilocks3. The negative cases change the
root or witness count, truncate the stream or damage a Goldilocks3
row. The other baselines use solc 0.8.34. Sort and cosets reuse the
Solidity controls and inputs from e-5b-2. Both direct layouts cost
more than those specialized Lean layouts.

A larger check, `bash /tmp/adder-dx/e5c/more.sh` with `T` set to
the absolute tests/array directory, `ROOT` to the checkout and `D` to
the script directory, repeats the two comparisons with 5,000 random
inputs each plus 64 directed inner stops for the filter. It also
compares a Solidity fallback forwarding by STATICCALL to the direct
Solidity baseline. All calls agree. These sets overlap the first two
rows and are counted separately.

| Kernel | Calls | Direct / forwarded / solc gas | Direct ratio | Forwarded ratio |
|---|---:|---:|---:|---:|
| oddTotals | 5,000 | 3,032 / 5,771 / 5,818 | 0.521 | 0.992 |
| filterPair | 5,064 | 26,537 / 29,342 / 26,702 | 0.994 | **1.099** |

### Proof boundary

`lake build Arr.Statements` in `tests/array/formal` checks the
unconditional `Arr.filterPair_bytecode` against the source with
`[propext, Quot.sound]`. The first attempt at operation 18 needs a
word 18 deep among 21. The successful plan has `REGIONS 512`. Its
proof uses ordinary saved words through nested forks and the inner
break. The generator moves a saved entry to the next scratch word in
the mutants of `fsegOk`, `aforkValOk` and `asegOk`. The array check
refuses 126 filter mutants including those three, 1,163 in all
(`grep -c '^/-! Refused:' formal/FilterPairTamper.lean` and
`grep -h '^/-! Refused:' formal/*Tamper.lean | wc -l` in tests/array).
The theorem uses the modeled EVM and parameterized hash. It does
not prove the Solidity baseline, gas, real memory limits or the
verifier protocol. The four files Lang, Plain, Evm and Check are
unchanged.

The other new test and all six original probes have
`outcome` with the same axioms. Only the filter adds a checked
artifact. `oddTotals` stays under `out/` and is built by the
`workspace` check. The original graph probes have no new bytecode
theorem or tamper result. The e-5b-2 sort and cosets proofs still
refer to their own bytes. First refusals from `bash direct.sh` and
the corresponding `GenArr.main` on `Arr.oddTotals.kernel` follow.

| Graph | First refusal |
|---|---|
| merkleK | At PC 93, ISZERO sees `.len 8` for `alen 8` where node 9 must be identified. Layout previously needed depth 17 of 20. |
| baseTreeK, extTreeK | At PC 16, MUL sees literals 48 or 192 and 17 instead of a named length. The nested layout needed depth 18 of 22. |
| sortK, oddTotals | At PC 17 the branch expects node 7 and the folded comparison is literal zero. |
| cosetsK | At PC 118 the loop on body 1 has no matching entry with the named count. The count is 17. |
| batchInvK | Layout reaches a choice between distinct arrays, `aite 9 8 93` in the source graph. |

The first four rows stop before a proof of the deep spill itself
is needed. A general proof must transport the equality of a literal
or length with the named graph value, retain length evidence for an
alias after mutation and bound the result of a counted loop.
`GenArr.news` currently accepts a small literal or a direct comparison
already established on the path. It cannot take Rust's inferred bound
on trust.

### Regression measurements for c34f45a

In `.context/heldout/stark128/e5c`, `bash heights.sh` splits the
same valid Fr255 cases by height. Each row is six calls. All four
`evmrun diff` and `evmrun cost` comparisons agree.

| Height | Adder / solc mean execution gas | Ratio |
|---|---:|---:|
| 5 | 22,322 / 12,602 | **1.771** |
| 12 | 56,744 / 30,049 | **1.888** |
| 21 | 100,280 / 51,983 | **1.929** |
| 27 | 130,366 / 67,567 | **1.929** |

Commands ran under `LEAN_NUM_THREADS=3 WATCH_KB=8388608 perl
/tmp/adder-dx/e5c/watch.pl LABEL`. Peak RSS is sampled every 0.1 s
in MiB. Group includes child processes and combined also counts
concurrent builds. No watchdog termination or timeout occurred.
Two early exploratory commands used the invalid option `--wide 0`
and exited 101 before a memory sample. The measured builds use
`--swap 6`. Compiler and generator refusals are recorded above.

| Command | Result | Seconds | Process | Group | Combined |
|---|---|---:|---:|---:|---:|
| `make test` | 140 passed | 17.8 | 807 | 1,424 | 2,359 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 18 directories passed | 233.6 | 2,814 | 3,272 | 3,272 |
| `bash verify.sh` | 6 exports, 5 layouts and comparisons | 36.9 | 1,405 | 1,418 | 1,418 |
| `bash heights.sh` | 4 subsets passed | 0.3 | 6 | 10 | 981 |
| `bash /tmp/adder-dx/e5c/more.sh` | direct and forwarded calls agree | 4.0 | 8 | 14 | 1,693 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical after commit | 487.5 | 2,214 | 3,732 | 3,732 |
| `make heldout LEAN_NUM_THREADS=3` | 6 directories passed | 34.3 | 116 | 125 | 125 |

The held-out command specifies
`HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`.
These are all the top-level held-out Makefiles providing `check`.
The separate stark128 comparison above runs the original probes.
Summing fields 1 and 4 of the held-out log lines containing
`inputs agree` gives 60,826 matches including 10,809 reverts. The
losses remain rpow (1.086), SPHINCS row 1 (1.193–1.744) and plain
SPHINCS (1.180–1.726).

## Direct proofs and nested tree bounds (e-5c-2, 1e4419e)

All five direct graphs from e-5c-1 now have source-to-bytecode
theorems. The three trees beat the Solidity controls on the valid
and reverting samples. The coset routine still costs over three
times as much. These are standalone calls on the same inputs as
e-5c-1. The verifier targets at the top of this document are unchanged.

### What the checker requires

* `lengthViewOk` changes the meaning assigned to a stack slot only
  where Lean proves the two descriptions agree. The PC and memory
  must be identical. A fixed length, the length of an array after
  updates and its graph word can share a value. A scaled byte size
  stays a byte size. No old element becomes readable from a proof
  about length.
* `GenArr.news` uses a live region's capacity, a checked constant,
  a scaled size or a guarded subtraction. For a derived count it
  checks the initial zero, the actual trip count and the projection.
  `tally_turns` proves by induction that keeping the accumulator or
  adding one increases it by at most the number of turns. A new
  region still requires a proof of the strict bound below 2^32.
  Rust's estimate cannot discharge this obligation.
* A successful nested loop may preserve a projected input.
  `RefineArr.retained` follows earlier bodies. `rootsOk` checks
  that the corresponding run was required with those arguments.
  `GenArr.stages` proves agreement through each prefix of the
  requirements before using the resulting aliases. This keeps
  earlier failures independent of later successful calls.
* Bounds travel from a nested exit to the enclosing back edge and
  back into the next inner entry. Matching upper and lower bounds
  preserve lengths across each frame. In the trees the active count
  stays below or equal to both capacities. Within the inner loop
  `w ≤ i ≤ n` and the non-exit edge give `w ≤ i < n`. The second
  read of each array also needs the separate lookahead test.
  `Facts.derive_sound` checks the reasons for fixed sizes, lengths,
  equality and strict inequality. Disequality alone cannot give
  the direction of an inequality.
* The optimizer exposes the length test by reassociating a bitwise
  OR, checked by `Simplify.step_ok`. It groups a requirement-only
  choice with a later choice on the same condition in the same
  region when the inputs permit it. This also works without a
  conditional memory access. The requirement still runs on its
  original side. The ordinary branch proof checks the result.
* An equality exit can replace the runtime counter when the head
  invariant forbids overshooting, the entry and all continuing
  paths pay for the remaining gap and the first exit is an identity
  satisfying the requirements. At zero remaining turns the gap
  and the invariant force equality. `floop_stop_head` covers both
  LT and ISZERO of EQ. The Rust regression
  `equality_stops_only_when_the_index_cannot_skip_the_end` keeps
  the counter for a possible step of two. `FactsTest` rejects a
  missing ordering premise and a wrong guard.

### Reproduction and measurements

In local `.context/heldout/stark128/e5c`, `cmp out/$id.graph
out/$id.current` agrees for the five original exports from e-5c-1.
Use `adder lean out/$id.graph out $id --places 22 --beam 8
--shapes 0 --again 1 --swap 8` for the three trees and cosets.
For sort use `--shapes 0 --beam 3 --again 0 --swap 6` because the
wider search gave 23,909 gas on the same `bash measure2.sh` sample.
The tracked array layouts use `make -C tests/array regen` settings
with beam 10 for oddTotals and 5 for filterPair, both with
`--shapes 0 --again 1 --swap 6`. The wider filter search failed
at operation 18 with an operand 18 deep among 20 values.
The selected filter bytecode matches e-5c-1.

Count `BG 3` in `out/v2-merkleK.facts` and `BG 4` in
`out/goldilocks3-{baseTreeK,extTreeK}.facts`, using
`grep -c '^BG 3 '` or `grep -c '^BG 4 '`. Each has six checked
bounds for the four loads and two stores in its hot body. All
six omit the runtime index guard. Compare `grep -E '^(GUARD|FORK) '`
on `before/$id.plan` and `out/$id.plan`. The two pair forks at
node 37 or 39 become one at node 29 or 31 respectively, and the
new head uses GUARD 12 or 14. Node numbers change with lowering.

The first two rows use `make -C tests/array workspace` within
`make check`. The trees use `bash measure.sh v2-merkleK
goldilocks3-extTreeK goldilocks3-baseTreeK`. Sort and cosets use
`bash measure2.sh`. These run `evmrun diff` and `evmrun cost ...
path:any`. The old column repeats e-5c-1 with its commands above.
All numbers are measured mean execution gas in revm or byte counts.

| Kernel | Calls | Adder / solc B | Old gas | Adder / solc gas | Ratio |
|---|---:|---:|---:|---:|---:|
| oddTotals | 1,000 | 334 / 545 | 3,032 | 3,028 / 5,821 | 0.520 |
| filterPair | 1,064 | 879 / 684 | 25,951 | 25,951 / 26,031 | 0.997 |
| Fr255 merkleK | 24 | 472 / 814 | 77,428 | 36,967 / 40,550 | 0.912 |
| same, revert | 96 | 472 / 814 | 76,507 | 36,549 / 40,045 | 0.913 |
| Goldilocks3 baseTreeK | 24 | 724 / 1,118 | 149,077 | 63,023 / 66,449 | 0.948 |
| same, revert | 144 | 724 / 1,118 | 77,503 | 34,200 / 38,061 | 0.899 |
| Goldilocks3 extTreeK | 24 | 782 / 1,163 | 164,545 | 77,530 / 78,476 | 0.988 |
| same, revert | 144 | 782 / 1,163 | 87,728 | 43,869 / 48,023 | 0.914 |
| Fr255 sortK | 3,100 | 501 / 460 | 22,971 | 22,444 / 36,827 | 0.609 |
| Fr255 cosetsK | 3,600 | 281 / 164 | 6,895 | 6,344 / 1,861 | **3.409** |

All 9,220 calls agree including the 384 reverts. The model matched
the execution price on every call. `bash heights.sh` splits the same
24 valid Fr255 calls into six per height. Adder / solc gas was
10,786 / 12,602 at height 5, 27,099 / 30,049 at 12,
47,724 / 51,983 at 21 and 62,258 / 67,567 at 27.
These samples do not estimate the aggregate Merkle cost in a verifier.

### Direct proofs and negative tests

The five local source theorems use `bash prove2.sh $id`,
`bash kernel2.sh ${k}Artifact` and `bash review2.sh $id`, where
`k=${id#*-}`. The review checks the source theorem and runs the
generated tamper file. The watched batch was `bash final.sh v8
v2-merkleK goldilocks3-baseTreeK goldilocks3-extTreeK v2-sortK
v2-cosetsK`. The local script `bash reproduce-c2.sh` combines the
individual export, build, proof and measurement commands for reuse
under the watchdog. For the two tracked cases use the generator
from `make -C tests/array proofs`, then `lake env lean
Arr/${k}Artifact.lean` in `tests/array/formal`, and the
`Statements` and `tamper` checks in `make check`.

Time is the artifact proof command alone, excluding generation
and tamper. RSS is sampled in MiB every 0.1 s with
`LEAN_NUM_THREADS=3 perl /tmp/adder-dx/e5c2/watch.pl LABEL COMMAND`
and an 8 GiB process and 12 GiB combined limit. The watch labels
are `v8${k}-proof` or `arr8${k}-proof`. Count tactic occurrences with
`grep -o 'decide +kernel' FILE | wc -l` and lines with
`grep -c 'decide +kernel' FILE` on the artifact. Count rejections
with `grep -c '^/-! Refused:' FILE` on the checked tamper file.

| Kernel | Seconds | Process / group MiB | Tactic occurrences / lines | Mutants refused |
|---|---:|---:|---:|---:|
| OddTotals | 2.6 | 1,902 / 1,957 | 111 / 111 | 119 |
| FilterPair | 4.9 | 1,642 / 1,696 | 121 / 110 | 126 |
| merkleK | 4.9 | 1,561 / 1,568 | 170 / 156 | 150 |
| baseTreeK | 16.1 | 3,599 / 3,606 | 235 / 218 | 158 |
| extTreeK | 17.5 | 3,947 / 3,954 | 237 / 220 | 158 |
| sortK | 4.2 | 1,511 / 1,518 | 175 / 158 | 150 |
| cosetsK | 2.8 | 1,432 / 1,439 | 103 / 92 | 124 |

The five direct probes refused 740 mutants. The fourteen
`tests/array/formal/*Tamper.lean` files refused 1,282 including
the two tracked rows. Mutants change a length view, region capacity,
scale, range test, trip count or tally increment, assume a successful
projection too early, omit the ordering at a strict comparison or
remove the no-overshoot bound at an equality exit.

Each source theorem has the form `Runs cd code (.of (f ...))` and
`#guard_msgs` checks `#print axioms` for `[propext, Quot.sound]`.
It covers return or revert in the modeled EVM with the model's
hash function. The Solidity comparisons, gas, hash security, full
verifier and protocol soundness are outside this proof.
`git diff ab99d93..1e4419e -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
is empty.

### Final regression

No watchdog kill or out-of-memory event occurred. Two intermediate
baseTreeK proof attempts hit the 200,000-heartbeat limit while
elaborating the old body entry proof with extra aliases. Watch labels
`baseproof` and `baseproof2` recorded process / group peaks of
3,545 / 3,551 and 3,454 / 3,460 MiB. Generating the explicit
`EntryA.ofRoots` argument resolved the mismatch. An intermediate
review raced a rebuild of GenArr and could not find its object file
(`t7baseTreeK-review`, 1,300 / 1,306 MiB). The failed filter layout
above used 210 / 210 MiB (`hifilter-pair`). All final proofs ran
within the original memory limit.

Each top-level gate ran once. The rerun followed the artifact commit
`1e4419e`. Times and process / group peaks are the `gate*` rows in
`/tmp/adder-dx/e5c2/runs.txt`. The highest combined sample over all
runs was 5,759 MiB during check. The largest individual process
was the extTreeK proof at 3,947 MiB.

| Command | Result | Seconds | Process / group MiB |
|---|---|---:|---:|
| `make test` | 141 passed | 13.2 | 755 / 1,326 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 18 directories passed | 240.9 | 2,798 / 5,759 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | exit 0, byte-identical | 488.3 | 2,206 / 3,689 |
| `make heldout LEAN_NUM_THREADS=3` | 6 directories passed | 52.7 | 2,005 / 5,173 |

As in e-5c-1, pass
`HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`.
These are all top-level held-out Makefiles with a `check` target.
The stark128 probes run separately above. Sum fields 1 and 4 of
`inputs agree` in `gateHeldout.log` for 60,826 matching calls
including 10,809 reverts. The following are regression sets with
at least one reported ratio above 1.000, from
`grep 'inputs agree' target/check/*.log /tmp/adder-dx/e5c2/gateHeldout.log`.
The ratios compare the second implementation with each test's own
first control. Ranges include only losing cases.

| Command | Directory | Losing mean gas ratios |
|---|---|---:|
| check | tests/do | 1.137–1.138 |
| check | examples/babyjubjub | 1.102 |
| check | examples/exp64 | 1.213 |
| check | examples/sphincs | 1.025–1.509 |
| check | examples/starknet | 1.356 |
| heldout | rpow | 1.086 |
| heldout | sphincs-plain-row1 | 1.193–1.744 |
| heldout | sphincs-plain | 1.180–1.726 |

## Branches, temporary arrays and batch inversion (e-5d, c00164b)

### What the kernel checks

The Reader keeps the direct `Ap` for the source equation. It can also
emit a scheduled body. Before `arr_plain` can connect that body to
the source, the kernel must check an equality of the two `Ap.run`
terms for every call. The expression traversal, the choice of
schedule and the Rust layout search are outside the trusted base.
`Lang.lean`, `Plain.lean`, `Evm.lean` and `Check.lean` are unchanged
(`git diff 031e54a..c00164b -- formal/Adder/{Lang,Plain,Evm,Check}.lean`).

* A one-sided branch can lift its loops to the enclosing frame.
  The skipped side takes zero turns. If the test already establishes
  that the count is zero, the count itself suffices. Otherwise
  `maskedCount` and `replaceCount` carry the selection through the
  count used for the index as well. The ordinary `ran` requirement
  now applies on either path. Requirements between loops retain
  their guard and stores keep the old array on the inactive side.
  `GenArr` uses `knows_sound` to recover the guarded requirement on a
  failing path and the facts common to both paths at the join.
* A pure consumer of two different arrays can run on each side of the
  choice. The join then selects words. In `scaled` the empty result
  hashes one zero word and the other result hashes a separate array
  of input length. `ReadTest.selectBuffer` also checks the case of
  two arrays already live before the test. When a skipped loop returns
  the original array, the schedule can use the projection directly.
  `RefineArr` composes equalities for read-only projections on both
  sides of a required loop. `inheritedSize_ok` uses the live region
  and its checked capacity to bound a subsequent allocation.
* A zero-initialized row of loop-invariant length can occupy one
  additional region after the outer allocations. The loop carries
  that region and clears the written indices in reverse order.
  `eraseStep` and `eraseComm` cover repeated writes and indices outside
  the row. `loopExc_link` relates the extra slot to a fresh row at
  each iteration. Memory for the row is independent of the iteration
  count. The reset stores cost gas. The ordinary region checker sees
  every store, including those at the back edge.
* Closed numeric expressions can reduce to a numeral by definitional
  reduction if evaluation fails. This handles a counted power at a
  constant argument. The source equation still has to pass.
  A wide stack prefix can use an explicit permutation when the
  search for an ordered prefix fails. Every emitted swap goes through
  the existing checker.

The Reader accepts more allocations than the layout supports. Scheduling
currently handles one-sided outer branches with a passive return or a
word-only continuation, and a single straight-line temporary zero buffer
in a stateful loop with a literal or captured length. There is no general
allocator for escaping rows, multiple nested buffers, or capacities
that vary by turn. A later consumer that needs to carry two unrelated
array bases through arbitrary further control flow can still fail.
An exported graph alone does not certify layout.

### Measured calls

Run `make -C tests/array scoped` for the first two rows (solc 0.8.34,
via IR, 500 runs, Osaka). The other rows use `bash measure.sh v2 goldilocks3`
and `bash wide.sh` in the local `.context/heldout/stark128/e5d` directory.
Each runs `evmrun diff` and `evmrun cost ... path:any`. The Solidity controls
call the original field libraries with the same calldata loads and return
the hash of the output array (solc 0.8.36, via IR, 500 runs, Cancun).
Gas is mean execution gas. Ratios are Adder divided by the control.

| Kernel and input | Calls (reverts) | Bytes Adder / solc | Gas Adder / solc | Ratio |
|---|---:|---:|---:|---:|
| scaled | 1,000 (136) | 147 / 450 | 584 / 1,818 | 0.321 |
| buckets | 1,000 (100) | 147 / 398 | 1,705 / 5,226 | 0.326 |
| Fr255 batchInvK, small | 264 (0) | 633 / 611 | 33,866 / 9,994 | 3.389 |
| Fr255 batchInvK, wide | 256 (0) | 633 / 611 | 34,910 / 10,283 | 3.395 |
| Fr255 batchInvK, failure | 137 (137) | 633 / 611 | 816 / 1,992 | 0.410 |
| Goldilocks3 batchInvK, small | 264 (0) | 1,392 / 922 | 30,356 / 27,119 | 1.119 |
| Goldilocks3 batchInvK, wide | 256 (0) | 1,392 / 922 | 31,278 / 27,943 | 1.119 |
| Goldilocks3 batchInvK, failure | 137 (137) | 1,392 / 922 | 5,516 / 6,766 | 0.815 |

All 3,314 comparisons and cost checks agree. Small inputs cover lengths
0 through 32. Wide inputs use lengths 1 through 32 with nonzero canonical
field values, including all three Goldilocks coefficients and the value
one below the modulus. Failure inputs put a zero in each position for
lengths 1 through 16 and include the rejected length 2^32. The success
paths of both batch kernels cost more. Fr255's Lean source uses a
255-turn binary exponentiation where the Solidity library calls the
modexp precompile (see `Field.lean` and the `Fr255.sol` input to
`baseline.mjs`). No breakdown of the difference is assumed.

### Reproduction and proof scope

In the held-out directory source `env.sh` first. For each row below,
`bash one.sh $id` reads the original probe, exports the graph, runs
`adder lean` with `--shapes 0 --again 0 --swap 6` and beam 6 or 4
respectively, and generates the artifact. Check it with
`"$L" -o ${k}Artifact.olean ${k}Artifact.lean`. Run
`bash review.sh v2-batchInvK inheritedSize "guarded failure" aturn_fails`
or `bash review.sh goldilocks3-batchInvK inheritedSize arevertOk aentryOk`
for the source theorem and tamper checks. For the tracked kernels see
`tests/array/formal/Arr/Statements.lean` and `make -C tests/array check`.
Each source-level `Runs` theorem has only `[propext, Quot.sound]`.
The counts use `grep -c 'decide +kernel' *BatchArtifact.lean` and
`grep -c '^/-! Refused:' *BatchTamper.lean` with analogous globs in
`tests/array/formal`. Times and MiB below come from the finalGen,
finalProof and finalReview rows of `/tmp/adder-dx/e5d/runs.txt`.
Each pair is peak process / group RSS.

| id, k | Read through generation, s (MiB) | Artifact, s (MiB) | Review, s (MiB) | Decisions | Refused |
|---|---:|---:|---:|---:|---:|
| v2, FrBatch | 5.6 (1,413 / 1,420) | 4.4 (1,563 / 1,563) | 3.3 (1,373 / 1,380) | 141 | 139/139 |
| goldilocks3, GoldBatch | 8.4 (1,440 / 1,446) | 8.7 (1,766 / 1,766) | 3.8 (1,402 / 1,409) | 137 | 130/130 |

The proof covers return and revert in the modeled EVM relative to
the Lean source and its hash parameter. Agreement with Solidity and
the gas model is sampled. The theorem does not establish the correctness
of the cryptography, actual memory availability or gas sufficiency,
or verification of a whole proof.

### Remaining probe limits

Compare the earlier `stark128/e5b/after.txt` with
`bash batch.sh final batchInvK selectorsK oodsK deepK friK verifyK entry`,
`bash stage.sh` and `bash explain.sh` under e5d. The last script traces
a diagnostic copy of the compiler. It is outside the proofs.
The four-second budget is per source equation in this survey.
A timeout leaves the equation unresolved. Body numbers below identify
indexed counts missing a `hiBelow` proof at `Ap.checked` (word range).
For those bodies the conditional loop requirement check passed.

| Probe | Fr255 v2, before → now | Goldilocks3, before → now |
|---|---|---|
| batchInvK | Ap.checked → Runs | export → Runs |
| selectorsK | Ap.checked → link timeout | no such probe |
| oodsK | Ap.checked → link timeout | link timeout → link timeout |
| deepK | closed power → loopId_link, word vs array and word | loopId_link → same, array turn at offsets 17540 vs 2308 |
| friK | allocation → counts 13, 16, 17 | allocation → counts 35, 46 |
| verifyK | closed power → counts 57, 60, 61 | allocation → counts 74, 85 |
| entry | allocation → counts 58, 59, 62, 63 | allocation → counts 76, 86, 87 and allocation length at node 144 |

The watch stopped two development builds at the process cap. The first
Goldilocks3 scheduling proof (`g5`, 67.3 s, 8,327 / 8,332 MiB) now uses
explicit equations for bindings and captured values. An exploratory
`scaled` with a masked subtraction as its count (`new4`, 55.5 s,
8,270 / 8,320 MiB) hit the cap in artifact checking. The tracked kernel
uses the actual input length and still joins different arrays. The
exploratory variant remains unverified. Neither stop required a higher cap.

### Final regression

Each top-level command ran once under `perl /tmp/adder-dx/e5d/watch.pl`
with `LEAN_NUM_THREADS=3`. The gate rows of `runs.txt` give elapsed
seconds and peak RSS in MiB. The highest combined reading was 9,385
MiB during check. Rerun followed the artifact commit.

| Command | Result | Seconds | Process / group MiB |
|---|---|---:|---:|
| `make test` | 141 passed | 14.9 | 808 / 1,416 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 18 directories passed | 587.7 | 3,040 / 9,385 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | exit 0, byte-identical | 503.8 | 2,208 / 3,549 |
| `make heldout LEAN_NUM_THREADS=3` | 6 directories passed | 177.0 | 3,025 / 5,175 |

Pass the same `HELDOUT` argument listed in e-5c-2. The six directories
have check targets. The separate stark128 tests are above.
Summing columns 1 and 4 of the `inputs agree` lines gives 818,592
comparisons including 138,387 reverts across `target/check/*.log`
and 60,826 including 10,809 reverts in `/tmp/adder-dx/e5d/gateHeldout.log`.
These count comparisons, so the same input may occur more than once.
The losing regression ratios from those lines match the e-5c-2 table.

The array tamper run checked 1,452 refusals including 98 for scaled
and 72 for buckets. The four new proofs account for 439 refusals,
including a swapped branch, a missing loop requirement, a failure on
the passing path, a length inherited from the wrong array and a stale
region after a clearing store. Use `grep -c '^/-! Refused:' tests/array/formal/*Tamper.lean`
and the two review commands above.

## Whole-verifier source equations (e-5e)

Implementation commits `96eaa9a`, `0ab467d` and `7952566`. The four trust files are unchanged.

### Bounds and source correspondence

A loop now inherits the bounds of captured words. Each expression is
evaluated in the enclosing bound environment, before any slots of the
new frame are populated. The proof of `captureB_ok` uses the separation
of the state and capture indices. A mask selects just those initial
words known to fit. The turn must prove that those same positions fit
on every successful exit, including a break. An arbitrary accumulator
alongside a length therefore need not fit. The bound here is one EVM
word (less than 2^256). Region allocation still has a separate 2^32
obligation in the backend.

The reader shares repeated scalar folds within a frame, restores the
cache after an alternative, and starts with an empty cache inside a
turn. Before scheduling, it removes unused array captures and renumbers
the retained frame. A pure loop in the source may occur under a
projection, and its first occurrence can be in a different order from
the reader's bindings. Match the state encoding and, for competing
loops, compare counts, initial states and turns. These comparisons
guide proof search. Lean still checks the resulting application of
`loopId_link` and the continuation at a fresh result.

Array links use explicit equations for helper applications, lets,
choices and loop continuations. Selecting a known test retains the
proof of that selection. Otherwise conversion can evaluate the
arithmetic of the next test just to compare the two continuations.
Intermediate statements quantify over the current local context.
For the scheduling equation, expose the changed trie paths, abstract
common payloads and specialize the proved continuation at the actual
values. A raw body that already checks can skip optional rescheduling
on a large input. In either case the exported body itself must pass
`Ap.checked` by kernel reduction. The three regression statements in
`Adder.ReadTest` cover a captured length, reversed order of two pure
loops and a chain of four dependent 255-turn folds.

### Direct bytecode

At deep loop entries, arrange the accessible suffix without touching
the older prefix. When the first needed operand is too deep, park
the suffix in scratch and reload entry operands last. Compute the next
allocation boundary before a loop can drop its predecessor. The proof
generator establishes pending regions before entering their loops and
uses the existing length and copy rules. For a staged requirement check
the empty prefix has value `none`. Giving this value explicitly to
`Eq.refl` avoids comparing two complete node lists at the first step.
This one proof line also changes in the scaled fixture.

### Source probes

In `.context/heldout/stark128/e5e`, with `D=/tmp/adder-dx/e5e` and
`LEAN_NUM_THREADS=3`, run the following. The driver copies the original
probes and adds a per-equation limit and `#print axioms`. It runs
`lean --run final/$id.lean` under `perl "$D/watch.pl"`. The summary
checks the axiom lines and counts the exported graph with `wc -l`
after removing the axiom report. The time includes import, proof,
axiom traversal and graph export. The two peaks for each run are
the largest process RSS and the total RSS of its group, in MiB,
sampled at approximately 0.1 s intervals.

```bash
fr=(v2-{selectorsK,oodsK,constraintsK,hornerK,poseidonK,deepK,friK,verifyK,entry})
g=(goldilocks3-{oodsK,constraintsK,hornerK,poseidonK,deepK,friK,verifyK,entry})
bash run90 final "${fr[@]}"
bash run90 final "${g[@]}"
bash summarize "${fr[@]}" "${g[@]}"
```

| Source | Probe | Lines | Seconds | Process / group MiB |
|---|---|---:|---:|---:|
| Fr255 | selectorsK | 364 | 1.7 | 1,378 / 1,384 |
| Fr255 | oodsK | 1,036 | 5.8 | 1,511 / 1,517 |
| Fr255 | constraintsK | 634 | 1.7 | 1,452 / 1,459 |
| Fr255 | hornerK | 47 | 1.1 | 1,322 / 1,328 |
| Fr255 | poseidonK | 106 | 1.1 | 1,351 / 1,358 |
| Fr255 | deepK | 946 | 3.0 | 1,479 / 1,486 |
| Fr255 | friK | 1,131 | 3.1 | 1,496 / 1,503 |
| Fr255 | verifyK | 4,193 | 35.5 | 2,102 / 2,108 |
| Fr255 | entry | 4,394 | 76.6 | 2,163 / 2,170 |
| Goldilocks3 | oodsK | 7,178 | 19.1 | 2,446 / 2,452 |
| Goldilocks3 | constraintsK | 5,082 | 7.9 | 2,064 / 2,070 |
| Goldilocks3 | hornerK | 90 | 1.0 | 1,328 / 1,335 |
| Goldilocks3 | poseidonK | 580 | 1.3 | 1,372 / 1,379 |
| Goldilocks3 | deepK | 2,398 | 4.6 | 1,652 / 1,658 |
| Goldilocks3 | friK | 4,804 | 12.0 | 2,015 / 2,022 |
| Goldilocks3 | verifyK | 13,463 | 100.7 | 3,749 / 3,756 |
| Goldilocks3 | entry | 13,674 | 188.6 | 3,791 / 3,797 |

The measured runs are the `release-` rows of `$D/runs.txt`.
After the retained-helper fix, `bash confirm "${fr[@]}" "${g[@]}"`
uses the release build and checks each graph and axiom report
against its previous run with `cmp`. Goldilocks3 entry used 14 s
per equation, the others 90. Neither sets a time budget on the
whole file. The order in the log starts with the largest four
probes, then the remaining Fr255 and Goldilocks3 components.

Checking `Ap.checked` before constructing the source proof reduced
observed peak process RSS on Goldilocks3 verifyK and entry from
4,315 and 4,905 MiB to 3,749 and 3,791 MiB. Compare the
`final-goldilocks3-verifyK` and `l82-goldilocks3-entry` rows.
Runs overlapped with other jobs, including the optimizer rerun.
These are single observations. All final source runs stayed under
4 GB RSS. The goal of a few seconds per file is still open.
Sampling the earlier verifyK with `sample PID 1` showed expression
replacement, case splitting and simplification. A late sample
was traversing declarations in `#print axioms`. These samples
give no breakdown of elapsed time.

All 17 source equations depend on `[propext, Quot.sound]`. These are
equalities between source outcomes and graph outcomes. They say
nothing about the validity of a STARK protocol.

### First layout refusal

Run `bash high v2-verifyK graph` and `bash high goldilocks3-verifyK graph`
under the same watch. The command is
`adder lean out/$id.graph out "$id" --shapes 0 --beam 3 --again 0 --swap 6 --places 16`.
The initial probes used explicitly scheduled exports from `bash bare`.
The Fr255 export is identical by `cmp`. The final Goldilocks3 graph
differs, so the same probe was run on that graph as well. Each
refused before layout in about 0.1 s, too fast to sample its RSS.

`src/words.rs` refuses a turn with more than one `ran` or with both
a `ran` and a direct requirement, before stack layout or size checks.
Both graphs hit both restrictions. Count bodies from zero with
`awk '/^B$/{b++} /^Q .*ran:/ && NF>2 {print NR,b-1,$0;exit}' out/$id.graph`.

| Graph | Body | Line | Inner failure sites | Other requirements |
|---|---:|---:|---|---:|
| Fr255 | 66 | 3,002 | 106, 137 | 7 |
| Goldilocks3 | 91 | 10,041 | 86, 117, 152 | 10 |

A layout must preserve failure order across those inner loops and
ordinary tests, including the data of the first failure. No byte size,
execution gas or bytecode theorem for a full verifier follows yet.

### Fr255 execution and proof checks

In the same directory run `node baseline.mjs`, `bash high v2-selectorsK graph`,
`bash high v2-oodsK graph`, `bash measure.sh selectorsK oodsK`,
`bash prove selectorsK buildS` and `bash prove oodsK buildO`.
Wrap each `high` and `measure.sh` with `perl "$D/watch.pl" LABEL`.
The proof driver wraps each Lean invocation. The Solidity fallback
calls the original library and returns raw bytes, with local solc
0.8.36, via IR, 500 runs and Cancun. The fallback includes calldata
handling. `evmrun diff` compares the two bytecodes on both sets and
`evmrun cost` checks the model on their concatenation with `path:any`.
Each row is the measured mean of 64 matching executions.

| Kernel | Path | Adder B | solc B | Adder gas | solc gas | Adder / solc |
|---|---|---:|---:|---:|---:|---:|
| selectorsK | return | 2,616 | 2,013 | 67,568 | 51,355 | 1.316 |
| selectorsK | revert | 2,616 | 2,013 | 26,804 | 34,308 | 0.781 |
| oodsK | return | 10,257 | 12,137 | 93,980 | 96,426 | 0.975 |
| oodsK | revert | 10,257 | 12,137 | 93,994 | 96,334 | 0.976 |

The returning OODS cases use zero mixing coefficient and zero samples.
These are synthetic component calls. The cost model agrees on all
exercised paths. Two paths per kernel had no calls.

| Kernel | Layout s (process / group MiB) | Artifact s (process / group MiB) | Kernel decisions | Refused | Tamper s (process / group MiB) |
|---|---:|---:|---:|---:|---:|
| selectorsK | 9.3 (736 / 743) | 11.8 (1,780 / 1,780) | 247 | 150 / 150 | 2.3 (1,408 / 1,408) |
| oodsK | 42.8 (1,877 / 1,883) | 41.6 (2,871 / 2,871) | 446 | 169 / 169 | 4.3 (1,696 / 1,696) |

Use `grep -c 'decide +kernel' {selectorsK,oodsK}Artifact.lean` and
`grep -c '^/-! Refused:' {selectorsK,oodsK}Tamper.lean`. Proof time
is `lean -o NAMEArtifact.olean NAMEArtifact.lean` alone. The final
checks `lean selectorsKCheck.lean` and `lean oodsKCheck.lean` took 0.9 s
(1,198 / 1,198 MiB) and 0.8 s (1,267 / 1,267 MiB). Both prove
`Runs` for the source call with `[propext, Quot.sound]`. This covers
the modeled outcomes for arbitrary calls, excluding gas, Solidity
equivalence and the security of the verifier.

### Resource observations

Two development checks of the selectors artifact, `s40pr` and `lc`,
were terminated by the watch at 8,223 / 8,223 and 8,201 / 8,201 MiB
(process / group) while isolating the empty requirement prefix.
A separate experiment expanding products by projections reached
8,272 / 8,276 MiB on Goldilocks3 verifyK and the watch stopped it
as well. That change was discarded. No larger allowance was used.
There were 18 other terminated trials,
including abandoned timing and diagnostic runs. The highest among
them was `auditd`, 8,121 / 8,121 MiB. The old entry experiments
`l75-v2-entry` and `l75-goldilocks3-entry` were stopped at peaks
of 7,228 / 7,233 and 6,166 / 6,171 MiB. RSS is sampled and can
differ from physical footprint under compression. During the stopped
entry experiments macOS reported a peak physical footprint of 11.1G
(`grep footprint "$D/late.sample"`). The watcher limits RSS. It does
not bound physical footprint or rule out peaks between samples.
Other attempts with short equation deadlines returned kernel timeout
errors. Two short overlaps
during development ran three Lean processes before the extra job
was stopped. The combined samples for those runs reached 5,847
and 5,703 MiB. A two-seat lock now serializes excess watch jobs.
The combined RSS high during development was 10,171 MiB.
Use `grep 'exit 143' "$D/runs.txt"` and
`sort -nk11 "$D/runs.txt" | tail` for the individual records.

| Trial | Seconds | Process / group MiB | End |
|---|---:|---:|---|
| `l6-v2-oodsK` | 72.2 | 8,065 / 8,069 | stopped |
| `l10-v2-constraintsK` | 36.1 | 6,737 / 6,743 | stopped |
| `l28-v2-verifyK` | 107.0 | 6,557 / 6,561 | stopped |
| `auditc` | 49.2 | 5,244 / 5,244 | stopped |
| `auditd` | 58.8 | 8,121 / 8,121 | stopped |
| `s40pr` | 35.5 | 8,223 / 8,223 | watch |
| `mark1` | 30.1 | 6,573 / 6,573 | stopped |
| `s41` | 28.0 | 6,460 / 6,460 | stopped |
| `s42` | 22.0 | 4,869 / 4,869 | stopped |
| `after` | 11.6 | 4,662 / 4,662 | stopped |
| `align` | 17.7 | 6,278 / 6,278 | stopped |
| `lc` | 26.4 | 8,201 / 8,201 | watch |
| `l44-v2-oodsK` | 25.5 | 4,737 / 4,744 | stopped |
| `l50-goldilocks3-friK` | 48.1 | 1,540 / 1,547 | stopped |
| `osamp` | 48.3 | 1,713 / 1,713 | stopped |
| `l63-v2-oodsK` | 145.1 | 1,446 / 1,446 | stopped |
| `l65-v2-verifyK` | 7.0 | 1,684 / 1,684 | stopped |
| `l73-goldilocks3-entry` | 93.9 | 2,274 / 2,280 | stopped |
| `l75-goldilocks3-entry` | 198.1 | 6,166 / 6,171 | stopped |
| `l75-v2-entry` | 194.3 | 7,228 / 7,233 | stopped |
| `l84-goldilocks3-verifyK` | 133.1 | 8,272 / 8,276 | watch |

### Regression and recovery

Use `perl "$D/watch.pl" LABEL make …` with `LEAN_NUM_THREADS=3`.
The top-level check ran once and exited 2. In an array program with a
separately compiled helper the new path moved the caller's bind
inside the helper and failed to prove `sortUnique.link`. Commit
`0ab467d` tries conversion first for a nonempty function table.
The resumed array tests then found stale references in generated
tamper proofs. Regenerating the proof files changed state names in
Sort and OddTotals. Commit `7952566` synchronized them. There was
no edit to any `artifacts/` file.

Count Rust passes with `awk '/test result:/{s+=$4} END{print s}' "$D/gatetest.log"`
and directory passes with `grep -c 'check passed' "$D"/{checkTests,resumeExamples}.log`.
The recovery runs use the Makefile targets from the interrupted check.
The six test and twelve example checks passed, including `tests/control`
pulled in as a prerequisite. During recovery, two parallel directory
builds spawned at least four Lean child processes at once under Lake.
The cap on top-level jobs did not constrain Lake's own fan-out.

| Command | Result | Seconds | Process / group MiB |
|---|---|---:|---:|
| `make test` | 142 passed | 12.9 | 838 / 924 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | failed at Arr.Functions | 102.4 | 2,208 / 9,257 |
| `cd tests/array/formal && lake build Arr.Functions` | passed | 14.5 | 1,741 / 1,800 |
| `make lean` | passed, including ReadTest | 13.2 | 2,196 / 2,260 |
| `make -j2 CHECK_JOBS=2 check@tests/{array,do,hash,meaning,straight}` | failed at SortTamper | 78.4 | 2,013 / 9,444 |
| `make -C tests/array proofs` | passed | 13.1 | 1,357 / 1,416 |
| Same test targets after regeneration | 6 passed | 130.3 | 2,347 / 6,130 |
| `make -j2 CHECK_JOBS=2` with all `check@examples/*` targets | 12 passed | 407.0 | 3,026 / 7,960 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | exit 0, byte-identical | 515.3 | 2,214 / 4,150 |
| `make heldout LEAN_NUM_THREADS=3` | exit 0, 6 passed | 167.6 | 3,029 / 4,959 |

The optimizer rerun followed `7952566`. The last OODS proof overlapped
the start of heldout, with three Lean processes observed including
two Lake children. Combined RSS reached 7,106 MiB during heldout.
Use the same `HELDOUT` argument as e-5c-2,
`HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`.
The stark128 Makefile has no check target. The separate probes above
cover the requested components.

Use `awk '/inputs agree,/{n+=$1;r+=$4} END{print n,r}' target/check/*.log`
and the same command with `"$D/gateheldout.log"` for heldout.
The totals are 818,592 comparisons with 138,387 reverts and 60,826
with 10,809 reverts, respectively. These can count the same input more
than once. The losing B/A ranges agree with the e-5c-2 table.
`grep -c '^/-! Refused:' tests/array/formal/*Tamper.lean` gives
1,452 refusals in the array suite, separate from the 319 above.
`git diff b23f107 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
is empty.

## e-6a — Stateless precompiles on Osaka

The call model takes an arbitrary function from a fixed precompile and
bytes to an optional list of bytes. `Chain.precompile` defaults to
failure. Existing named records can omit the field. Positional constructors require all fields, so
`DoArr.noAFns` and `Meaning.callOf` now use named records.

`git diff --numstat 5ceff29 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
gives Lang +44, Plain +11, Evm +18 and Check +1, all with zero deletions.
The new constructor made the old exhaustive match in `cexec` fail to
compile. Its approved new case is exactly `| .staticcall => .fail`.
`PrecompileTest.lean` checks that refusal and the EVM decoder. GAS
remains unsupported. STATICCALL fails in the model unless the gas word
equals `W - 1` and the address is in 1–17 or 256. The compiler emits
PUSH0 followed by NOT. On a real EVM the forwarded gas is still subject
to EIP-150.

### What is proved

The reader uses two projections of the same call, the status and a word.
`matchCall` relates a source match on `Option Nat` to those projections.
Both references in the plan identify the address and input via the
lowered graph. The emitted block performs one call. `PureCall.call_to`
checks both nodes and the decoded instruction sequence, then composes
`Rom.Block` with `Back`. The input starts 32 bytes above the output.
The block clears the output word before calling, reads the word on
either outcome and leaves the status for the caller's branch.
`PureCall.padded` proves truncation and right padding for every return
length, including zero. Failure leaves the zero word in place and
returns a distinct status. Successful empty output and failure therefore
remain distinguishable.

Scratch starts after all live regions, above word zero. A reserved
tail cannot be reused as fresh memory. Where a later allocation needs
the tail, `untouched` proves it was zero and `wipe_block` restores it
by copying from past the end of code. The selectors artifact exercises
this path. The backend accepts up to 14 whole input words or one
calldata slice. It rejects dynamic scratch before a later allocation.
Mixed parts, partial-word inputs and additional output words are outside
this lowering. The byte interface itself can represent longer results.

All four source-to-bytecode theorems and the plugin use only
`[propext, Quot.sound]`. They relate source outcomes to the modeled EVM
for every chain. They do not prove precompile mathematics, the Ethereum
implementations, availability at a given fork, Solidity equivalence,
gas sufficiency, stack limits or a complete verifier. In particular,
a real precompile can run out of forwarded gas even if the caller can
finish. The abstract function does not model this dependence on gas.

### Differential results

Run `make -C tests/array precompiles` for the first three rows.
The second SHA run restricts the starting offset to the calldata
with `cap:0:68`. In `.context/heldout/stark128/e6a`, use
`bash measure.sh batchInvK selectorsK`. `cmp` confirms the Solidity
binaries and inputs are identical to e-5d for batch inversion and
e-5e for selectors. The local Lean copy threads the call through the
inverse, batch inversion and selectors. It preserves the explicit zero
test and replaces the exponentiation loop with
`modexpWord cd x P_MINUS_2 P`. The held-out originals are unchanged.

| Kernel and path | Inputs | Adder / solc bytes | Mean execution gas, Adder / solc | Ratio |
|---|---:|---:|---:|---:|
| power | 1,000 | 95 / 280 | 4,370 / 4,801 | 0.910 |
| sha | 1,000 | 55 / 232 | 328 / 753 | 0.436 |
| sha, offset below 68 | 1,000 | 55 / 232 | 328 / 753 | 0.436 |
| batchInvK, return | 264 | 632 / 611 | 9,879 / 9,994 | 0.988 |
| ↳ length 0 | 8 | 632 / 611 | 4,824 / 747 | 6.458 |
| ↳ lengths 1–25 | 200 | 632 / 611 | 8,889 / 9,226 | 0.963 |
| ↳ length 26 | 8 | 632 / 611 | 13,150 / 13,150 | 1.000 |
| ↳ lengths 27–32 | 48 | 632 / 611 | 14,298 / 14,207 | 1.006 |
| batchInvK, revert | 137 | 632 / 611 | 822 / 1,992 | 0.413 |
| selectorsK, return | 64 | 2,660 / 2,013 | 42,826 / 51,355 | 0.834 |
| selectorsK, revert | 64 | 2,660 / 2,013 | 26,795 / 34,308 | 0.781 |

All 3,529 comparisons agreed, counting the two SHA runs separately.
The four indented rows partition the 264 returns. For the partitions
run the following in e6a after sourcing `env.sh`.

```sh
f=out/v2-batchInvK
for r in 1,8 9,208 209,216 217,264; do
  sed -n "${r}p" out/batchInvKok.txt >out/subset.txt
  "$ROOT/target/release/evmrun" diff "$f.sol.hex" "$f.hex" 0 0 00000000 in:out/subset.txt each
done
```

The empty case still pays for a speculative call. For larger arrays the
extra per-element work outweighs the savings. The earlier loop-based
success means were 33,866 and 67,568 gas respectively. The new batch
revert costs 6 gas more than e-5d. The failure samples test application
reverts including zero input, without forcing an actual precompile
failure. The proof covers the latter as well.

`evmrun cost` in the same commands checks the layout model. Its figures
are 314, 221, 1,069 and 3,651 for power, sha, batchInvK and selectorsK.
The model counts a warm access at 100 gas and excludes variable
precompile work. The differential measurements include the actual
charge. Four of eight modeled selector paths were unvisited.

### Proof reproduction

Use `D=/tmp/adder-dx/e6a`, `LEAN_NUM_THREADS=2`, `CHECK_JOBS=1`
and `RERUN_JOBS=2`. The local `perl "$D/watch.pl" LABEL command …`
serializes watched commands, samples RSS every 100 ms and stops a group
above 5,000 MiB per process or 5,500 MiB combined. Times and peaks below
come from `$D/runs.txt`. Run `bash "$D/users" power sha` at the root
for the two new iterations of the array Makefile's export, build,
structured proof and tamper recipes. `lake build Arr.Statements` in
`tests/array/formal` checks the final declarations. In the local e6a
directory run `bash prove batchInvK ba` and `bash prove selectorsK se`.
Both use `adder lean out/v2-$k.graph out v2-$k --shapes 0 --swap 6`,
adding `--beam 12 --again 1` and `--beam 6 --again 0` respectively.

Proof time is the separate `lean -o …Artifact.olean …Artifact.lean`
command. The final held-out `lean …Check.lean` runs each took 0.8 s
at 1,304 / 1,304 and 1,261 / 1,261 MiB. Each cell with RSS reports
seconds followed by process / group MiB. Count checks and refusals with
`grep -c 'decide +kernel' …Artifact.lean` and
`grep -c '^/-! Refused:' …Tamper.lean` on the four generated pairs.

| Kernel | Artifact proof | Kernel decisions | Refused | Tamper proof |
|---|---:|---:|---:|---:|
| power | 1.0 (1,373 / 1,373) | 19 | 25 / 25 | 1.0 (1,344 / 1,344) |
| sha | 0.9 (1,371 / 1,371) | 19 | 26 / 26 | 0.9 (1,340 / 1,340) |
| batchInvK | 4.5 (1,540 / 1,540) | 136 | 146 / 146 | 2.2 (1,390 / 1,390) |
| selectorsK | 13.2 (1,826 / 1,826) | 245 | 160 / 160 | 4.3 (1,450 / 1,450) |

The mutants change the decoded target, gas argument, input and output
locations and lengths, zeroing store, call instruction, status tags
and branch sides. One additional selector mutant changes the scratch
clear. Each is a rejected checker claim proved by the Lean kernel.

### Regression and resource use

No process was killed or manually stopped. The largest sampled RSS was
3,044 MiB for one process and 4,883 MiB for the group. Read columns
7 and 9 of `$D/runs.txt`. The top-level check exited 2 when
`Meaning.callOf` supplied only one positional field to `Chain.mk`.
The first four directories had passed. After the fixture correction
in `99e5f54`, the remaining Makefile targets all passed. The top-level
command was run once. The optimizer rerun followed both commits.

| Watched command | Result | Seconds | Process / group MiB |
|---|---|---:|---:|
| `make test` | 144 passed | 12.9 | 853 / 995 |
| `make check CHECK_JOBS=1 LEAN_NUM_THREADS=2` | stopped at tests/meaning | 276.6 | 2,369 / 3,429 |
| `make -j1 CHECK_JOBS=1 LEAN_NUM_THREADS=2 check@tests/meaning check@tests/straight` | both passed | 49.8 | 1,684 / 3,276 |
| `make -j1 CHECK_JOBS=1 LEAN_NUM_THREADS=2 $(printf 'check@%s ' examples/*)` | 12 passed | 789.2 | 3,044 / 4,883 |
| `make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2` | exit 0, byte-identical | 921.4 | 2,211 / 2,465 |
| `make heldout LEAN_NUM_THREADS=2` with the six directories below | exit 0 | 177.1 | 2,950 / 3,581 |

Pass `HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"`.
The stark128 directory lacks a check target. Its two probes ran separately.

`awk '/test result:/{s+=$4} END{print s}' "$D/gatetest.log"` counts
the Rust tests. `grep 'check passed' "$D"/{gatecheck,resumeTests,resumeExamples}.log`
lists all 18 directories. `grep -c '^/-! Refused:' tests/array/formal/*Tamper.lean`
counts 1,503 refusals including power and sha. Sum fields 1 and 4
of `grep -h 'inputs agree,' target/check/*.log` for 821,592 comparisons
and 138,387 reverts. In `$D/gateheldout.log` the totals are 60,826
and 10,809. These include repeated inputs. The losing mean B/A ratios
in those same lines match the e-5c-2 regression table above.

## Loop frames, addresses and branches (e-7a, 457c543)

### The bar

Each entry gives mean execution gas / runtime bytes. The two Adder builds
use the same graphs, search flags and input files. The base is `5ceff29`.
The ratio divides the final mean by solc's mean. The three tree means fell by
3.0–3.7%. All three still exceed their strict targets.

| Kernel | solc | Before | After | Gas saved | Ratio | Target |
|---|---:|---:|---:|---:|---:|---:|
| Fr255 merkleK | 40,550 / 814 | 36,967 / 472 | 35,599 / 440 | 1,368 | 0.878 | <31,000 missed |
| Goldilocks3 baseTreeK | 66,449 / 1,118 | 63,023 / 724 | 60,705 / 668 | 2,318 | 0.914 | <54,000 missed |
| Goldilocks3 extTreeK | 78,476 / 1,163 | 77,530 / 782 | 75,197 / 726 | 2,333 | 0.958 | <66,000 missed |
| Fr255 sortK | 36,827 / 460 | 22,444 / 501 | 22,071 / 491 | 373 | 0.599 | — |
| Fr255 oodsK | 96,426 / 12,137 | 93,980 / 10,257 | 91,985 / 9,851 | 1,995 | 0.954 | — |
| Fr255 selectorsK | 51,355 / 2,013 | 67,568 / 2,616 | 67,285 / 2,539 | 283 | 1.310 | — |

**Two runs stopped at the group limit.** The first check and the
waiting hash2 proof job were killed at a sampled group peak of
5,506.61 MiB (limit 5,500). The largest individual sample was
3,036.39 MiB (limit 5,000). Both passed in separate runs. The first
heldout attempt exited on missing Solidity imports.

The table above counts returns. The table below separates the calls
that reverted. Each `evmrun diff` matched solc, including the revert
bytes. The cost model matched the path of every call. Some possible
paths were never taken. The last column counts rejected mutations,
before and after, separately from the number of EVM calls.

| Kernel | Returns | Reverts | Revert gas solc | Before | After | Mutants refused |
|---|---:|---:|---:|---:|---:|---:|
| merkleK | 24 | 96 | 40,045 | 36,549 | 35,197 | 150 / 150 |
| baseTreeK | 24 | 144 | 38,061 | 34,200 | 33,034 | 158 / 159 |
| extTreeK | 24 | 144 | 48,023 | 43,869 | 42,695 | 158 / 159 |
| sortK | 3,100 | 0 | — | — | — | 150 / 150 |
| oodsK | 64 | 64 | 96,334 | 93,994 | 91,999 | 169 / 168 |
| selectorsK | 64 | 64 | 34,308 | 26,804 | 26,777 | 150 / 151 |

### What changed in the compiler

* **Dead loop parameters.** Starting at uses in ordinary operations,
  stops, requirements and results, walk back through the initial and
  next values of each slot, including edges between nested loops.
  Project dead forwarded slots out of the physical frame. Preserve the
  logical graph, computed results and memory effects. For merkleK the
  inner head drops slots 7 and 8 and the outer head drops 5 and 6.
  The inner head now needs three instructions instead of six.
* **Byte offsets.** Share the scaled index across bases. Fold a known
  nonzero length or index into a byte literal. Where a preceding offset
  is available, try `off(i) + 32*k` for `off(i+k)`, removing the
  scalar addition when the address was its only use. `nextOff_to`
  proves the word identity including wraparound. The layer kernel
  saves 30 gas and four bytes overall. A separate two-read probe
  uses one shift and one displacement and rejects 22 mutants.
  The loop entry rule does not transport an offset tag as a scalar
  invariant. General loop-carried byte offsets and arbitrary strides
  such as 48 and 192 remain open. A schedule may keep a second shift
  when the unscaled increment is live.
* **Guards.** A second candidate allows splitting a bitwise AND of
  two bits or an OR used as a test when the right side alone needs
  an independently bounded array read. The eager version competes
  with it. A shared read or store does not justify a split. The
  existing bounds pass already put the tree's sibling load after the
  first branch, with `FORK`, `INTO` and a shared `BLOCK`. The first
  two cheap conditions still run together. No extra saving on those
  trees is attributable to this new candidate.
* **Instructions.** Match commuted operands before inserting a swap,
  preserving the modulus position. At single-use branches, consume
  inequality by XOR, drop paired zero tests or exchange the arms
  for a zero test. Numeric predicates elsewhere retain their exact
  values. Two hashes of the same two words in opposite orders can
  share a suffix with a conditional SWAP1, one pair of stores and
  one KECCAK. The proof visits the suffix with each arm's own witness.
  The ordered comparison is LT. No GT opcode was added.
* **Memory.** Sibling loops start their constant tables at the same
  address above live storage. CODECOPY fills each table on entry.
  Tables live together within a single loop keep distinct ranges.
  A checked two-loop probe with four and two entries takes four table
  words, down from six. At one turn each the model falls from 299 to
  293 gas (memory 21 to 15), both 388 bytes, with 15 mutants refused.
  Mutable arrays retain their regions. `RegionsOk` and `newOk` rely
  on the predecessor regions and fresh zero memory above them.
  Reclaiming a dirty interval requires a lifetime and initialization
  proof, including any aliases, before the checker can accept reuse.
  There is no measured saving from mutable array coloring here.

On merkleK, successive development builds with `--again 0` gave
36,669 / 464 after frame projection, 36,449 / 446 after the first
branch, literal and hash changes, and 35,599 / 440 after the remaining
predicate and layout changes. These are cumulative measurements.
The modeled inner turn went from 374 to 358 on all three trees.
The outer turn went from 529 to 483 on Fr255 and 559 to 495 on
Goldilocks3. These nested costs overlap.

A candidate layout must fit the stack, memory and size of the old
layout and pass the path, turn and gas comparisons when both build.
The old schedule remains available. During development an unconditional
split changed sort-unique unfavorably. Keeping the eager candidate
restored the original bytes. A run of `evmrun diff … each` comparing
old and new directly found 26,318 cheaper and zero dearer calls out
of 67,315 (3,812 above and 63,503 in the array suite excluding the two
ROM rows). The remaining calls tied. This tests the samples only.

### Array programs

Each row includes reverts in the mean. The inputs column gives total
calls / reverts. The last column subtracts the old mean from the new one.
Identical displayed means can hide small per-call differences.

| Artifact and corpus | Inputs | solc gas / B | Before gas / B | After gas / B | Change |
|---|---:|---:|---:|---:|---:|
| window | 5000 / 0 | 1167 / 287 | 242 / 73 | 224 / 64 | -18 |
| sort-unique sort | 5001 / 1 | 34744 / 839 | 11280 / 433 | 11280 / 433 | 0 |
| sort-unique words | 5001 / 1 | 28396 / 839 | 9053 / 433 | 9053 / 433 | 0 |
| layer | 5001 / 1 | 5918 / 604 | 1082 / 162 | 1052 / 158 | -30 |
| batch-inv | 5001 / 1 | 45591 / 812 | 28894 / 492 | 28894 / 492 | 0 |
| run-max words | 5001 / 1 | 5134 / 549 | 1170 / 172 | 1170 / 172 | 0 |
| run-max sort | 5001 / 1 | 6745 / 549 | 1687 / 172 | 1687 / 172 | 0 |
| pack-runs sort | 5001 / 2143 | 9245 / 758 | 2270 / 192 | 2269 / 192 | -1 |
| pack-runs words | 5001 / 3020 | 6397 / 758 | 1568 / 192 | 1568 / 192 | 0 |
| distribute | 3004 / 177 | 11397 / 390 | 3569 / 192 | 3569 / 192 | 0 |
| scan-rows | 3123 / 2520 | 1074 / 438 | 528 / 248 | 463 / 223 | -65 |
| digest | 4152 / 0 | 508 / 190 | 105 / 22 | 105 / 22 | 0 |
| tagged | 4152 / 0 | 1401 / 319 | 509 / 134 | 503 / 129 | -6 |
| odd-totals | 1000 / 0 | 5821 / 545 | 3028 / 334 | 3028 / 334 | 0 |
| filter-pair | 1064 / 0 | 26031 / 684 | 25951 / 879 | 25951 / 879 | 0 |
| scaled | 1000 / 136 | 1818 / 450 | 584 / 147 | 580 / 145 | -4 |
| buckets | 1000 / 100 | 5226 / 398 | 1705 / 147 | 1644 / 142 | -61 |
| tariff | 5000 / 0 | 438 / 223 | 93 / 52 | 93 / 52 | 0 |
| score | 5144 / 0 | 704 / 301 | 507 / 140 | 507 / 140 | 0 |

The original array proofs were replayed against the final library,
including all 16 guarded axiom reports. They rejected 1,452 mutants.
The new suite rejected 1,444. Seven layouts changed, including
pack-runs where one corpus has an unchanged rounded mean. The other
nine artifacts are byte-identical.

### Examples

The Merkle baselines are Solady and OpenZeppelin (OZ) for full paths,
Pair for two inputs, and Indexed for the last three rows. All five
Merkle bytecode theorems use only `[propext, Quot.sound]`, with 101
refused mutants across their generated tests.

| Program and inputs | Calls / reverts | solc gas / B | Before gas / B | After gas / B |
|---|---:|---:|---:|---:|
| verify, Solady | 5000 / 0 | 2817 / 186 | 2194 / 247 | 2194 / 247 |
| verify, OZ | 5000 / 0 | 3693 / 195 | 2194 / 247 | 2194 / 247 |
| verify-checked, Solady | 5000 / 0 | 2817 / 186 | 2355 / 333 | 2355 / 333 |
| verify-checked, malformed, Solady | 10000 / 6665 | 1057 / 186 | 858 / 333 | 858 / 333 |
| verify-checked, malformed, OZ | 10000 / 6665 | 1351 / 195 | 858 / 333 | 858 / 333 |
| verify-checked, value, Solady | 5000 / 5000 | 95 / 186 | 33 / 333 | 33 / 333 |
| pair | 5000 / 0 | 246 / 102 | 110 / 30 | 110 / 30 |
| verify-at | 5000 / 0 | 5166 / 357 | 2348 / 274 | 2348 / 274 |
| step-at | 5000 / 0 | 268 / 357 | 113 / 33 | 113 / 33 |
| step-at, cap 4 | 5000 / 0 | 268 / 357 | 113 / 33 | 113 / 33 |
| hash2, raw flat | 5000 / 0 | 28235 / 4334 | 12881 / 6350 | 12881 / 6350 |
| hash2, raw loop | 5000 / 0 | 28235 / 4334 | 17246 / 3863 | 17246 / 3863 |
| hash2, Lean flat | 5000 / 0 | 28235 / 4334 | 12926 / 6351 | 12926 / 6351 |
| hash2, Lean loop | 5000 / 0 | 28235 / 4334 | 17642 / 3872 | 17642 / 3872 |
| sponge, cap 8 | 5000 / 2486 | 20487 / 4514 | 9996 / 6533 | 9996 / 6533 |
| sponge, unrestricted | 500 / 500 | 2034 / 4514 | 77 / 6533 | 77 / 6533 |

The raw hash2 benchmark in examples/poseidon2 uses
`adder evm out/hash2.graph "$D/$R" hash2 --slack 2 --beam 32`.
It has a Rust lift check and an EVM comparison. For a Lean theorem
I exported a local `plain_kernel` over the example's permutation
and constants. It returns the first lane after starting with
`(felt (cd 0), felt (cd 32), 0, 0x20000000000000000)`.
The command `adder lean HashPair.graph "$R" HashPair --slack 2 --beam 32 --again 0`
gives different bytes from the raw benchmark. Both Lean layouts
passed the source theorem with `[propext, Quot.sound]`, the code and
fact tamper tests, and `evmrun diff baseline/out-r500/Harness.sol/Hash2Harness.json "$hex" 2 5000`.
Before and after bytes matched within each of the four rows.

The remaining losses in `make check` are listed below. The comparison
column follows each Makefile's A argument, including the direct Merkle
implementation for tests/do and the caller contracts for some SPHINCS
cases. The B artifacts and wrappers in these rows are identical on
both revisions. Sizes refer to the entry code of the comparison.

| B and corpus | Calls / reverts | Comparison gas / B | B gas / B, both builds | B/A |
|---|---:|---:|---:|---:|
| babyjubjub key | 6000 / 0 | 670 / 901 | 739 / 305 | 1.102 |
| exp64 Asks wrapper | 5512 / 340 | 6947 / 5485 | 8430 / 309 | 1.213 |
| SPHINCS known | 6 / 0 | 74387 / 12395 | 76913 / 3850 | 1.034 |
| SPHINCS forged | 8 / 0 | 53199 / 12395 | 80276 / 3850 | 1.509 |
| SPHINCS refused | 24 / 20 | 12653 / 12395 | 13007 / 3850 | 1.028 |
| SPHINCS signed | 200 / 0 | 74366 / 12395 | 76920 / 3850 | 1.034 |
| SPHINCS changed | 4800 / 0 | 54688 / 12395 | 80310 / 3850 | 1.469 |
| SPHINCS three bytes | 1 / 1 | 47 / 12395 | 53 / 3850 | 1.128 |
| SPHINCS caller known | 6 / 0 | 79269 / 345 | 81795 / 345 | 1.032 |
| SPHINCS caller forged | 8 / 0 | 58081 / 345 | 85158 / 345 | 1.466 |
| SPHINCS caller refused | 24 / 20 | 15288 / 345 | 15677 / 345 | 1.025 |
| SPHINCS caller signed | 200 / 0 | 79248 / 345 | 81802 / 345 | 1.032 |
| SPHINCS caller changed | 4800 / 0 | 59570 / 345 | 85192 / 345 | 1.430 |
| Starknet column with value | 2000 / 2000 | 45 / 19293 | 61 / 19122 | 1.356 |
| tests/do verify | 5000 / 0 | 2194 / 247 | 2496 / 96 | 1.138 |
| tests/do verify-at | 5000 / 0 | 2348 / 274 | 2669 / 103 | 1.137 |

### Proof scope and reproduction

The six source theorems state `Runs` for the exact emitted code and the
outcome of each original Lean function on an arbitrary call. Both builds
report only `[propext, Quot.sound]`. The final build refuses 937 mutants
across the six kernels. The checker still sees the original logical loop
state. `ArrLoop.lean` proves the new local offset and control-flow steps
from the EVM semantics. `GenArr.lean` emits the proofs and checks the
mutants. The generator distinguishes literal byte sizes from coincident
spill addresses and uses the equality of lengths when one allocation
uses another's length. Two development proofs exposed those cases in
baseTreeK and oodsK. Both kernels passed after the fixes.

These proofs cover source-to-bytecode behavior under the project's EVM
model. They leave the gas accounting, equivalence to Solidity, real
Keccak implementation, protocol security and end-to-end verifier outside
the theorem. A rejected mutant tests a particular check. The mutation
set varies with the instructions and proof steps that survive.

The following Bash commands use the local probe directory. Its `watch.pl`
samples process groups and descendants with `ps` every 80 ms, including
overlapping watched commands in this worktree. The limits are 5,000 MiB
per process and 5,500 MiB combined. All probe outputs are local. The
sibling files are inputs only.

```bash
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 RERUN_JOBS=2
export D=/tmp/adder-dx/e7a
export H=/Users/smstack/conductor/workspaces/adder/port-au-prince/.context/heldout
export S="$H/stark128"
watch_run() { perl "$D/watch.pl" "$@"; }

# On the baseline, with the release compiler saved as $D/base
watch_run build bash -ec 'make build; cp target/release/adder "$D/base"; make lean'
watch_run base-build bash "$D/run" build before
watch_run base-gas bash "$D/run" gas before
watch_run base-src bash "$D/run" src before
watch_run base-proof bash "$D/run" proof before

# On 457c543
watch_run build5 make build
watch_run lib8 bash -ec 'cd formal && lake build Adder.GenArr'
watch_run after-build bash "$D/run" build after
watch_run after-gas bash "$D/run" gas after
watch_run verified bash "$D/runfix" proof after
watch_run proofs3 make -C tests/array proofs
watch_run arr-gas bash "$D/array-gas"
watch_run each bash "$D/each"
watch_run hashbench bash "$D/hashbench"
watch_run paircheck bash "$D/paircheck"
# Resume from the saved hash2 layouts after the group stop
watch_run pairresume bash "$D/pairresume"
watch_run stride2 bash "$D/stride-test"
watch_run pairproof2 bash "$D/pairproof"
```

The final six proofs used `runfix`, the same driver with the independently
built copies of ArrLoop and GenArr first on LEAN_PATH. Both files match
the committed sources. For reproduction with the modules built in the worktree,
use `watch_run verified bash "$D/run" proof after`. The driver uses the following commands
from `$D`. Set `A` to the saved or current compiler, `E` to the release
evmrun, `L` to Lean 4.33.0 and `R` to `before` or `after`. Run this
body under the same watcher as the driver.

```bash
ROOT=$PWD
export LEAN_PATH="$ROOT/formal/.lake/build/lib/lean:$D:$S/v2/out:$S/goldilocks3/out:$ROOT/examples/sphincs/spec/.lake/build/lib/lean"
cd "$D"
mkdir -p "$R"
for id in v2-merkleK goldilocks3-baseTreeK goldilocks3-extTreeK v2-sortK v2-selectorsK v2-oodsK; do
  k=${id#*-}
  src=$S/e5c
  flags='--places 22 --beam 8 --shapes 0 --again 1 --swap 8'
  case $k in
    sortK) flags='--shapes 0 --beam 3 --again 0 --swap 6' ;;
    selectorsK|oodsK) src=$S/e5e; flags='--shapes 0 --beam 3 --again 0 --swap 6 --places 16' ;;
  esac
  b=$src/out/$id
  f=$R/$id
  "$A" lean "$b.graph" "$R" "$id" $flags
  if [[ $k == sortK ]]; then
    args="17 3000 $(cast sig 'sort(uint256[17])' | cut -c3-) in:$src/out/seq.txt"
    "$E" diff "$src/baseline/out-r500/Fixed.sol/Sort.json" "$f.hex" $args
    "$E" cost "$f.hex" "$f.gas" $args path:any
  else
    for s in ok bad; do
      data=$b.$s.txt
      if [[ $src == "$S/e5e" ]]; then data=$src/out/$k$s.txt; fi
      "$E" diff "$b.sol.hex" "$f.hex" 0 0 00000000 in:"$data"
    done
    if [[ $src == "$S/e5e" ]]; then cp "$src/out/${k}all.txt" "$f.txt"
    else cat "$b".{ok,bad}.txt >"$f.txt"; fi
    "$E" cost "$f.hex" "$f.gas" 0 0 00000000 in:"$f.txt" path:any
  fi
  cp "$src/"{$k,Gen$k,${k}Check}.lean .
  "$L" -o "$k.olean" "$k.lean"
  "$L" --run Gen$k.lean structured ${k}Artifact "$f".{hex,facts,plan,low} ${k}Artifact.lean
  "$L" -o ${k}Artifact.olean ${k}Artifact.lean
  "$L" ${k}Check.lean
  "$L" --run Gen$k.lean tamper ${k}Tamper ${k}Artifact "$f".{hex,facts,plan,low} ${k}Tamper.lean
  "$L" ${k}Tamper.lean
  grep -c '^/-! Refused:' ${k}Tamper.lean
done
```

For the array rows run `make -C tests/array diff nested slices workspace scoped rom`.
For the example rows use `make -C examples/merkle diff` and
`make -C examples/poseidon2 diff`. Replay the printed `evmrun diff`
commands using the corresponding files from `git archive 5ceff29 tests examples`
for the old bytes. For comparisons between compiler versions substitute
the original hex file for the Solidity argument and append `each`.

### Resource limits and final regression

All RSS numbers are sampled MiB. The process column gives the largest
individual RSS observed during that command, including overlapping
watched jobs. The group column includes the other watched jobs in
Belgrade, excluding Track 1. The first check reached 17 of 18 directories.
Two Starknet modules built together under Lake while the loaded hash2
generator was waiting. Both watched groups exited 137. Building the
modules individually and running the rest in sequence avoided another
collision. The first heldout run exited 2 because the local copy lacked
Solidity imports. Copying `sort`, `stwo/src-repo/src` and
`stwo/verify/unit/src` from the sibling fixed the missing paths.

| Command or probe | Outcome | Seconds | Process MiB | Group MiB |
|---|---|---:|---:|---:|
| Six baseline layouts | passed | 94.68 | 1878.16 | 1884.89 |
| Six baseline EVM comparisons and costs | passed | 2.94 | 9.53 | 16.88 |
| Six baseline proofs and tamper tests | passed | 108.96 | 2858.17 | 2864.88 |
| Six final layouts | passed | 188.93 | 2248.88 | 3563.84 |
| Six final EVM comparisons and costs | passed | 2.76 | 34.25 | 57.11 |
| Six final proofs and tamper tests | passed | 111.01 | 2867.70 | 5122.84 |
| Original array proofs and mutants | passed | 58.88 | 1789.97 | 3783.48 |
| Per-call gas comparison | passed | 6.14 | 1359.38 | 1499.11 |
| Raw hash2 builds and comparisons | passed | 243.89 | 2769.12 | 5120.20 |
| `make test` | 147 passed | 20.14 | 586.36 | 696.27 |
| First check | killed | 822.54 | 2867.70 | 5506.61 |
| Lean hash2 builds and waiting generator | killed | 627.29 | 2860.56 | 5506.52 |
| Lean hash2 proofs resumed | passed | 77.44 | 2360.33 | 2367.00 |
| Serial Starknet builds | passed | 135.58 | 2546.22 | 2614.44 |
| First heldout | missing imports | 2.58 | 1288.12 | 1356.30 |
| `make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2` | byte-identical | 905.16 | 2207.31 | 2607.02 |
| `make check CHECK_JOBS=1 LEAN_NUM_THREADS=2` | 18 passed | 301.05 | 2749.75 | 2803.38 |
| `make heldout LEAN_NUM_THREADS=2` | 6 passed | 161.73 | 3036.39 | 3115.94 |

The check completed 818,592 comparisons including 138,387 reverts.
The held-out packages completed 60,826 including 10,809 reverts.
A single input can contribute to more than one comparison. The
artifact rebuild followed commit `457c543`. The only files changed
under formal are ArrLoop and GenArr. The trusted-file diff and
the search for added proof escapes both returned no lines.

The local held-out directory contains copies of the six Makefile
packages and their Solidity dependencies. The two SPHINCS packages
exercise different build targets. The row1 root imports only the
source module. Its EVM comparisons do not imply a new bytecode
proof. The stark128 probes ran separately as above.

```bash
mkdir -p .context/heldout
for name in arrays draw imt-do rpow sphincs-plain-row1 sphincs-plain; do
  rsync -a --exclude=.lake --exclude=.git "$H/$name" .context/heldout/
done
mkdir -p .context/heldout/stwo/{src-repo,verify/unit}
rsync -aL "$H/sort" .context/heldout/
for k in stwo/src-repo stwo/verify/unit; do
  rsync -aL "$H/$k/src" ".context/heldout/$k/"
done
watch_run final-test make test
watch_run netwarm bash "$D/warm" examples/starknet
watch_run rerun make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2
watch_run final-check make check CHECK_JOBS=1 LEAN_NUM_THREADS=2
watch_run heldout2 make heldout LEAN_NUM_THREADS=2
awk '/inputs agree,/{n+=$1;r+=$4} END{print n,r}' target/check/*.log
awk '/inputs agree,/{n+=$1;r+=$4} END{print n,r}' "$D/heldout2.log"
git diff 5ceff29 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean
git diff -U0 5ceff29 HEAD -- '*.lean' | grep -E '^\+.*\b(sorry|axiom|native_decide)\b'
```

### Held-out regression inputs

These rows use the supplied artifacts unchanged. Gas and size
describe the existing programs on both revisions. The table records
the actual comparison made by `make heldout`.

| Artifact and corpus | Calls / reverts | Baseline gas / B | Adder gas / B | Ratio |
|---|---:|---:|---:|---:|
| sort, sort | 5001 / 1 | 32541 / 770 | 11280 / 433 | 0.347 |
| sort, words | 5001 / 1 | 26095 / 770 | 9053 / 433 | 0.347 |
| m31, nonzero | 5000 / 0 | 3704 / 1167 | 2706 / 580 | 0.731 |
| m31, zero | 120 / 120 | 1245 / 1167 | 546 / 580 | 0.438 |
| m31, words | 5001 / 3210 | 2885 / 1167 | 1703 / 580 | 0.590 |
| cm31, nonzero | 5000 / 0 | 5952 / 1167 | 5905 / 899 | 0.992 |
| cm31, zero | 120 / 120 | 1700 / 1167 | 1034 / 899 | 0.608 |
| cm31, words | 5001 / 3210 | 4339 / 1167 | 3468 / 899 | 0.799 |
| q19 | 1500 / 0 | 59436 / 914 | 22257 / 717 | 0.374 |
| q22 | 1500 / 0 | 75142 / 914 | 27180 / 717 | 0.362 |
| q31 | 1500 / 0 | 131166 / 914 | 44351 / 717 | 0.338 |
| qany | 1000 / 0 | 76662 / 914 | 26768 / 717 | 0.349 |
| draw | 5006 / 0 | 785 / 389 | 662 / 385 | 0.843 |
| imt-do | 5000 / 3041 | 195246 / 986 | 93113 / 13583 | 0.477 |
| rpow | 5000 / 1066 | 3274 / 208 | 3554 / 224 | 1.086 |
| sphincs-plain-row1, known | 6 / 0 | 74387 / 12395 | 89480 / 5559 | 1.203 |
| sphincs-plain-row1, forged | 8 / 0 | 53199 / 12395 | 92756 / 5559 | 1.744 |
| sphincs-plain-row1, refused | 24 / 20 | 12653 / 12395 | 15094 / 5559 | 1.193 |
| sphincs-plain-row1, signed | 200 / 0 | 74366 / 12395 | 89471 / 5559 | 1.203 |
| sphincs-plain-row1, changed | 4800 / 0 | 54688 / 12395 | 92730 / 5559 | 1.696 |
| sphincs-plain, known | 6 / 0 | 74387 / 12395 | 88520 / 5459 | 1.190 |
| sphincs-plain, forged | 8 / 0 | 53199 / 12395 | 91796 / 5459 | 1.726 |
| sphincs-plain, refused | 24 / 20 | 12653 / 12395 | 14934 / 5459 | 1.180 |
| sphincs-plain, signed | 200 / 0 | 74366 / 12395 | 88511 / 5459 | 1.190 |
| sphincs-plain, changed | 4800 / 0 | 54688 / 12395 | 91770 / 5459 | 1.678 |

## e-6b — Ordered failures and the first full execution measurements

**One manual stop, no RSS kills.** The first Fr255 layout probe
(`cv2verifyK`, exit 143 after 54.6 s, 21/21 MiB process/group) was
stopped after sampling the bounds search. The largest observed RSS was
5,109/5,109 MiB on the Goldilocks3 entry source proof. The watch sampled
process trees every 100 ms with limits of 5,500 MiB per process and
6,000 MiB in aggregate. The local relocation checks that ran alongside
the regression included that job in the aggregate limit.

**Status.** The four source-to-graph theorems and the three relocation
routines in each measured standard runtime are checked. None of the four
full programs has a source-to-bytecode `Runs` theorem. The six execution
measurements below use a separate experimental emitter in the private
workspace. They are not certified optimizer results.

### Ordered failure in a turn

`git merge --no-ff 74cfd70` brought Wave 1 into `746ba34` at `27a1939`.
The only merge conflict was in this document. Both the precompile tests
and Wave 1 ran in the combined check. Compare the trust boundary with
`git diff 746ba34 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
(empty). After merging, `cargo test` passed (21.5 s, 631/1,280 MiB)
and `cd formal && lake build` passed (15.3 s, 1,322/1,492 MiB).

Each nested requirement now carries the number of earlier direct tests.
The number survives sharing, simplification, lowering and witness emission.
The scheduler rejects variants crossing a failure boundary. The proof of a
mixed turn uses `Asked` for the ordered success prefix and `Refused` for
the first failure, including its exact bytes. Direct-only turns keep
their earlier compact witnesses.

`make -C tests/array nested` compares the new two-pass loop with solc
on flags 0 through 31. All 32 calls agreed, including 31 reverts.
Mean execution was 234 vs 643 gas (0.364×), size 339 vs 512 B. The cost
model agreed on each path. `Arr.twoPass_bytecode` uses only
`[propext, Quot.sound]`. `grep -c 'decide +kernel' tests/array/formal/Arr/TwoPassArtifact.lean`
counts 113 checks. The array tamper run includes 90 refusals for this
kernel including moving or dropping a nested failure. Reproduce with
`make -C tests/array tamper` and count `Refused:` in
`tests/array/formal/TwoPassTamper.lean`.

### Source proofs and first production refusal

Use `D=/tmp/adder-dx/e6b` and `H=.context/heldout/stark128/e6b`.
Commands below run in `$H` with `D` exported. The private copy passes
the call through field inversion, rejects zero explicitly and uses
`modexpWord cd x P_MINUS_2 P`, including failure of the call.
The originals are unchanged. These commands include the export and
the production layout attempt. The latter runs `adder lean` with
`--shapes 0 --beam 3 --again 0 --swap 6 --places 9`.

```sh
bash export.sh Constants Field Oods Fri Verifier Probes v2-verifyK v2-entry \
  GConstants GField GOods GFri GVerifier GApi GProbes goldilocks3-verifyK goldilocks3-entry
wc -l out/{v2,goldilocks3}{verifyK,entry}.graph
bash build d v2verifyK v2entry goldilocks3verifyK goldilocks3entry
```

| Source | Graph lines | Outcome s | Process/group MiB | Export s | Export MiB | First fresh result, body / lowered node |
|---|---:|---:|---:|---:|---:|---:|
| Fr255 verifyK | 4,099 | 37.7 | 2,330/2,330 | 1.0 | 1,303/1,303 | 64 / 209 |
| Fr255 entry | 4,300 | 81.5 | 2,569/2,569 | 0.9 | 1,305/1,305 | 66 / 209 |
| Goldilocks3 verifyK | 13,463 | 126.5 | 4,231/4,231 | 1.1 | 1,310/1,310 | 91 / 326 |
| Goldilocks3 entry | 13,674 | 222.4 | 5,109/5,109 | 1.1 | 1,312/1,312 | 93 / 326 |

All four `#print axioms` results for `.outcome` are
`[propext, Quot.sound]`. The ordered requirements are now representable.
Both FRI loops first fail layout with `returns array 0 ... without an input region`.
In the exported verify graphs, inspect the zero-based bodies with
`awk 'BEGIN{b=-1} /^B$/{b++} b==64 && /^(anew|AN|Q) /' out/v2verifyK.graph`
and use body 91 for Goldilocks3. The former makes eight arrays in a turn,
returning three new arrays. The latter makes seven and returns two.
The source arrays can shrink, and one initial array is empty. Assigning
the output the input's region would not prove its length or contents.
`RegionHolds` requires equality to capacity, and `astep_transfer` threads
the same bases and capacities around the back edge. A preflight now
reports this before the global bounds search.

### Execution experiment

The private `profile.mjs` reads the graphs, shares repeated arithmetic
subgraphs with up to two word inputs via JUMP, and represents arrays by
pointers to a length and consecutive words. Single-chain writes can be
deferred to a back edge. Fresh results are copied above the turn, then
restored over the retired heap. The fixed slots and this heap are a
different convention from the optimizer's region checker. In particular
the experimental emitter uses word zero as a heap pointer. Its artifacts
are for measurement only. The first constructor parameters of the entry
graph and chain ID 31337 are bound before lowering. Direct `verifyK`
uses its fixed standard parameters and omits the entry ABI checks.

```sh
bash harness.sh
perl "$D/watch.pl" bench7 bash probe v2 goldilocks3
node units.mjs
bash units Fu*.lean Gu*.lean
perl "$D/watch.pl" suite2 bash suite
perl "$D/watch.pl" traceb bash trace
```

`bash suite` regenerates Solidity references from local init code and
compares with the pinned reference files before comparing status and
all return or revert bytes. Constructor, getter and unit harnesses use
separate graphs and ABI adapters. The totals are not counts of calls to
one runtime. `bash probe` took 3.9 s (304/371 MiB) and `bash suite`
5.6 s (318/402 MiB).

| Family | Entry | Constructor | Getter | Unit | All |
|---|---:|---:|---:|---:|---:|
| Fr255 v2 | 46/46 | 11/11 | 3/3 | 81/81 | 141/141 |
| Goldilocks3 | 60/60 | 13/13 | 57/57 | 161/161 | 291/291 |

The local Osaka frame uses a 16M gas limit. Gas excludes transaction
intrinsic costs, the L1 floor, creation and the caller. Compare the
first line of `out/<id>.ops` with the first field of
`{v2,goldilocks3}/out/<id>.gas` from `bash trace`. The size is printed
by `bash probe`. All six entries fit EIP-170 and all six lose on gas.

| Entry fixture | Runtime B | Experimental gas | Solidity direct | Ratio |
|---|---:|---:|---:|---:|
| F27 | 21,036 | 4,001,591 | 1,057,449 | 3.784× |
| F24 | 21,036 | 4,259,346 | 1,108,831 | 3.841× |
| F24s | 21,036 | 4,730,631 | 1,309,144 | 3.614× |
| G28 | 24,050 | 7,960,413 | 2,272,979 | 3.502× |
| G26 | 24,051 | 8,902,534 | 2,439,632 | 3.649× |
| G26s | 24,051 | 9,208,590 | 2,482,646 | 3.709× |

The raw verifyK measurements from `bash probe` are 20,586 B and
3,999,845 gas (F27), 23,590 B and 7,958,343 gas (G28).
The following groups are disjoint. Run
`./frame out/F27.hex "$(cat out/F27.txt)" profile` and repeat for G28.
Non-call gas is grouped by instruction PC. The residual for STATICCALL
uses actual frame gas so temporary forwarded gas is counted only to
the extent consumed.

| Gas by routine | F27 | G28 |
|---|---:|---:|
| Main excluding STATICCALL | 1,683,208 | 2,391,822 |
| Forward copy | 1,026,943 | 2,819,119 |
| Read element | 672,901 | 923,368 |
| In-place change | 311,102 | 439,960 |
| Shared arithmetic | 0 | 1,206,152 |
| Hash array | 97,421 | 30,158 |
| Functional update | 71,625 | 22,729 |
| Restore | 53,992 | 47,192 |
| Save | 36,524 | 31,924 |
| Clone | 24,832 | 34,823 |
| Allocate | 10,551 | 13,166 |
| STATICCALL including precompile | 12,492 | 0 |

The copy cost includes clones and functional updates. It cannot all be
attributed to FRI compaction. Profiling by opcode instead gives MLOAD
605,286/1,118,376 and PUSH2 562,719/1,054,815. Avoiding unnecessary
clones and keeping more operands on the stack are candidates for
measurement. These costs are specific to this experimental layout.

### Verified parts of the heap experiment

`WordCopy.lean` checks the 58-byte shared copy routine and proves
the forward loop, overlapping downward copy and return via `Back`.
`HeapCall.lean` checks the 40-byte staging and 69-byte restoration
adapters. It proves the nested calls, header-based sizes, saved
pointers, cursor increments and preserved memory. `Relocate.lean`
proves the two-pass memory operation over a list of arrays. It allows
aliasing sources and zero-length payloads with a one-word header.
Under its nonwrap and layout premises the resulting packed image
uses the new lengths and preserves the live heap prefix.

`cd formal && lake build Adder.WordCopyTest` checks two complete
small EVM programs (85 and 227 B) against their calldata specifications.
It checks eight raw byte mutations and guards the axioms of both
`Runs` theorems and of `compact`, `save_call` and `restore_call`.
Each uses only `[propext, Quot.sound]`.

In the private directory, `bash certify F27 v2verifyK G28 goldilocks3verifyK`
runs `lean -s65536 --run "$ROOT/formal/HeapCert.lean" runtime.hex output.lean copyPC savePC restorePC`
then `lean -s65536 output.lean`. The generator takes instruction
offsets as hints. The proof checks the decoded instruction table
against the actual bytes in chunks, then each routine. The checks
below include 22 decoded-instruction mutations per runtime, counted
with `grep -c '^example' Heap*.lean`. Count the decisions with
`grep -c 'decide +kernel' Heap*.lean`. Both generated continuation
theorems report `[propext, Quot.sound]`.

| Runtime | Proof s | Process/group MiB | Decisions | Mutations rejected |
|---|---:|---:|---:|---:|
| Fr255 verifyK | 27.2 | 1,166/1,166 | 43 | 22/22 |
| Fr255 entry F27 | 27.6 | 1,185/1,185 | 43 | 22/22 |
| Goldilocks3 verifyK | 36.0 | 1,281/1,281 | 48 | 22/22 |
| Goldilocks3 entry G28 | 37.5 | 1,301/1,301 | 48 | 22/22 |

The table covers the relocation routines exclusively. The remaining
obligation is a state relation for the full caller that tracks pointer
slots, actual lengths, available heap space and aliases through every
turn, plus checked lowering of the rest of the program including helper
calls. The source proofs stop at the graph. No full verifier tamper
campaign or whole-program proof-size measurement is available. Fixture
agreement does not establish semantics on other inputs. Lean also
abstracts hash and precompile behavior, and does not prove gas, the
Solidity implementation or the cryptographic protocol.

### Regression

Export `LEAN_NUM_THREADS=2 CHECK_JOBS=1 RERUN_JOBS=2` at the root.
The commands below were run under `perl "$D/watch.pl" LABEL ...`.
`HELDOUT` selects all six directories providing the `check` target.
The additional stark128 Makefile has no such target. It is covered
by the separate runs above.

| Command | Seconds | Process/group MiB | Result |
|---|---:|---:|---|
| `make test` | 13.5 | 885/970 | 149 tests passed |
| `make check CHECK_JOBS=1 LEAN_NUM_THREADS=2` | 498.7 | 2,866/3,698 | passed |
| `make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2` | 924.9 | 2,208/2,726 | byte comparison passed at exit |
| `make heldout LEAN_NUM_THREADS=2 HELDOUT=".context/heldout/arrays .context/heldout/draw .context/heldout/imt-do .context/heldout/rpow .context/heldout/sphincs-plain-row1 .context/heldout/sphincs-plain"` | 52.3 | 2,003/3,608 | passed |

During the full rerun, keeping a projection used only for failure
regenerated one fact in `scan-rows.facts` (`A 2 10 is 8`). It was
committed as `883590c` during the run. The final comparison therefore
used the updated HEAD. A separate post-commit `bash "$D/post"`
(6.8 s, 1,360/1,427 MiB) regenerated scan-rows in another directory,
compared all its artifacts with `cmp`, compared generated Lean text,
built `Arr.Statements` and rechecked the scan-rows tamper file.
The standalone relocation modules were added after the full check.
A final `cd formal && lake build` and a generator test on the 227 B
runtime passed, including rejection of a staging PC of 61 in place
of 60 (`bash "$D/unitfinal"`, 6.4 s, 1,287/1,353 MiB).
## Scheduling, small arrays and hash scratch (e-7b)

### The bar

Each cell gives mean execution gas / runtime bytes on returning calls.
The Adder base is `74cfd70`. The last column divides the final gas by
solc's. The three tree targets from e-7a remain out of reach.

| Kernel | solc | Before | After | Gas saved | Ratio |
|---|---:|---:|---:|---:|---:|
| Fr255 merkleK | 40,550 / 814 | 35,599 / 440 | 35,011 / 437 | 588 | 0.863 |
| Goldilocks3 baseTreeK | 66,449 / 1,118 | 60,705 / 668 | 60,705 / 668 | 0 | 0.914 |
| Goldilocks3 extTreeK | 78,476 / 1,163 | 75,197 / 726 | 75,197 / 726 | 0 | 0.958 |
| Fr255 sortK | 36,827 / 460 | 22,071 / 491 | 21,381 / 485 | 690 | 0.581 |
| Fr255 oodsK | 96,426 / 12,137 | 91,985 / 9,851 | 91,985 / 9,851 | 0 | 0.954 |
| Fr255 selectorsK | 51,355 / 2,013 | 67,285 / 2,539 | 66,325 / 2,537 | 960 | 1.292 |

The same bytecode also handled the reverting inputs. The cost model
matched the path taken on every execution. Of 3,812 direct old/new
comparisons, 3,348 got cheaper and none got dearer. The two Goldilocks3 trees and
Fr255 OODS have identical code, facts, plan, lower graph and rewrite files
where present, so one proof of each covers both builds.

| Kernel | Returns / reverts | Revert gas, solc | Before | After | Mutants refused per build |
|---|---:|---:|---:|---:|---:|
| merkleK | 24 / 96 | 40,045 | 35,197 | 34,615 | 150 |
| baseTreeK | 24 / 144 | 38,061 | 33,034 | 33,034 | 159 |
| extTreeK | 24 / 144 | 48,023 | 42,695 | 42,695 | 159 |
| sortK | 3,100 / 0 | — | — | — | 150 |
| oodsK | 64 / 64 | 96,334 | 91,999 | 91,999 | 168 |
| selectorsK | 64 / 64 | 34,308 | 26,777 | 25,817 | 151 |

**Goldilocks3 oodsK and constraintsK have no runtime on either build.**
The Lean source theorems `G.oodsK.outcome` and `G.constraintsK.outcome`
use `[propext, Quot.sound]`. Exporting them reproduces the 7,178 and
5,082 line graphs after the axiom report is removed. Array lowering
rejects a choice between arrays outside the supported conditional
update form in OODS. In constraints a loop or call reads an older
version after an in-place write. Both failures precede scheduling.
They need a representation for those arrays or a proof that copies
can be avoided. Neither kernel has a `Runs` proof, mutants, gas, size
or solc comparison here. No result here measures a full verifier.

### What won

* **Scheduling.** In each pure run the optimizer computes Sethi–Ullman
  demand bottom up and visits the more demanding inputs first. Shared
  nodes are emitted once. At equal demand a last use goes nearer the
  top. The stack search sees the updated use counts and can consume
  that operand directly. A store, memory read, call, control transfer
  or implicit load of a spilled immediate ends a run. The ranking is a
  heuristic on DAGs. It does not certify a globally minimum stack.
  The pressure candidate accounts for all three wins in the six rows
  above. Structured trials also use the reduced array frames and group
  repeated tests, so the measured delta includes their interaction.
* **Rematerialization.** A second trial can push literals again and
  split a cheap instruction's live range across a gap of at least 12
  instructions. It needs at most one variable input, still live at
  the later use. No memory read is repeated. On the same 3,002 STWO
  states `externalLinearK` went from 19,506 / 2,265 to 18,770 / 2,215
  with scheduling, then 18,646 / 2,207 with rematerialization. Each
  call saved 736 then 124 gas. The current baseline ratio is 2.806,
  against the earlier 2.889 measurement. The result still costs
  2.682 times solc. Both endpoint proofs rejected 98 mutants each.
* **Unrolling and scalar replacement.** A field period with 2–4
  repetitions and at most 96 repeated operations can compete as
  straight code. A single unconditional array loop of 2–4 literal
  turns can expand to at most 64 nodes, with simultaneous state
  updates and the remaining count at each turn. No early exits,
  requirements, calls, nested loops or tables are expanded. The
  generated `flatOutcome` equality reduces both outcomes in the Lean
  kernel for an arbitrary call. Separately, `Rewrite.slot_ok` checks
  constant-index forwarding through at most eight functional updates
  of a fresh small array. An unknown index or an out-of-range read
  blocks forwarding. On `tagged` unrolling alone gave 364 / 95,
  and forwarding within that unrolling gave 294 / 69. The original
  cost was 503 / 129. All 4,152 calls improved.
* **Scratch.** A straight array turn with a known count above one
  can keep whole literal hash words at constant offsets from 32
  when every writer agrees. Other scratch users exclude the trial.
  `SEED` tells the generator which words to recover from actual entry
  memory. `aentryOk` and `astepOk` check the contents at entry and
  across the back edge. `Region.segView` accepts literal tags for
  fixed words. A dynamic capture needs a stronger invariant. No
  measured STARK saving is attributed to this pass.

The optimizer compares final layouts against the existing search.
It checks linked size, stack and memory limits and the model's path
and turn costs on structured candidates. A single unconditional loop
can use its actual literal trip count. For example the pressure
layouts for baseTreeK, extTreeK and Fr255 oodsK had smaller sizes
(667, 724, 9,844 bytes) and smaller one-turn estimates (1,308, 1,377,
9,820 gas), but failed the full comparison. Rematerializing OODS
brought the estimate to 8,581 and grew it to 15,130 bytes. It lost too.
STWO hash2 kept 7,191 bytes and 19,217 gas over 7,622 and 20,226.

Three small Lean programs isolate the transformations. The comparisons
here are between Adder versions on 1,000 inputs each. There is no solc
implementation of these probes. Each final program has a source `Runs`
theorem with `[propext, Quot.sound]`.

| Program | Before gas / B | After gas / B | Mutants refused |
|---|---:|---:|---:|
| Four slots, update 1 and 2, read 1, 2 and 0 | 135 / 50 | 48 / 20 | 12 |
| Fill four slots with index plus input, read 1 and 3 | 352 / 87 | 49 / 21 | 11 |
| Five hashes of [123, input word], read 0 and 3 | 753 / 103 | 717 / 103 | 69 |

### Other measured programs

On plain SPHINCS the first known answer remains 88,565 gas against
74,458. The two trial sizes were 5,536 and 5,588 bytes, both larger
than the retained 5,459. This verifier's `upto` form already implements
the short chain by cases. On hash2 the bar uses STWO, a separate
program from the examples/poseidon2 harness below.

| Program and inputs | Calls / reverts | solc gas / B | Before gas / B | After gas / B |
|---|---:|---:|---:|---:|
| STWO externalLinearK | 3002 / 0 | 6952 / 767 | 19506 / 2265 | 18646 / 2207 |
| STWO hash2, canonical | 5000 / 0 | 40420 / 2549 | 19217 / 7191 | 19217 / 7191 |
| STWO hash2, edges | 1132 / 0 | 40420 / 2549 | 19217 / 7191 | 19217 / 7191 |
| Plain SPHINCS, known | 6 / 0 | 74387 / 12395 | 88520 / 5459 | 88520 / 5459 |
| Plain SPHINCS, forged | 8 / 0 | 53199 / 12395 | 91796 / 5459 | 91796 / 5459 |
| Plain SPHINCS, refused | 24 / 20 | 12653 / 12395 | 14934 / 5459 | 14934 / 5459 |
| Plain SPHINCS, signed | 200 / 0 | 74366 / 12395 | 88511 / 5459 | 88511 / 5459 |
| Plain SPHINCS, changed | 4800 / 0 | 54688 / 12395 | 91770 / 5459 | 91770 / 5459 |
| Algebra ext4, Koala | 5000 / 0 | 1310 / 955 | 472 / 150 | 463 / 147 |
| Algebra ext4, KoalaLazy | 5000 / 0 | 1060 / 661 | 472 / 150 | 463 / 147 |
| BabyJubJub key | 6000 / 0 | 670 / 901 | 739 / 305 | 719 / 299 |
| key-early | 6000 / 0 | 670 / 901 | 245 / 327 | 243 / 322 |
| key-require | 6000 / 5800 | 681 / 901 | 209 / 320 | 208 / 315 |
| contract, points | 6000 / 0 | 670 / 901 | 281 / 681 | 279 / 671 |
| contract, require | 6000 / 5800 | 681 / 901 | 267 / 681 | 266 / 671 |
| contract, unknown selector | 1000 / 1000 | 100 / 901 | 59 / 681 | 59 / 671 |

### Array programs

These means include reverts. Direct old/new replay of the 17 non-ROM
rows found 5,152 cheaper calls and no increases in 63,503 comparisons.

| Program and inputs | Calls / reverts | solc gas / B | Before gas / B | After gas / B | Change |
|---|---:|---:|---:|---:|---:|
| window | 5000 / 0 | 1167 / 287 | 224 / 64 | 224 / 64 | 0 |
| sort-unique, sort | 5001 / 1 | 34744 / 839 | 11280 / 433 | 11280 / 433 | 0 |
| sort-unique, words | 5001 / 1 | 28396 / 839 | 9053 / 433 | 9053 / 433 | 0 |
| layer | 5001 / 1 | 5918 / 604 | 1052 / 158 | 1052 / 158 | 0 |
| batch-inv | 5001 / 1 | 45591 / 812 | 28894 / 492 | 28894 / 492 | 0 |
| run-max, words | 5001 / 1 | 5134 / 549 | 1170 / 172 | 1170 / 172 | 0 |
| run-max, sort | 5001 / 1 | 6745 / 549 | 1687 / 172 | 1687 / 172 | 0 |
| pack-runs, sort | 5001 / 2143 | 9245 / 758 | 2269 / 192 | 2269 / 192 | 0 |
| pack-runs, words | 5001 / 3020 | 6397 / 758 | 1568 / 192 | 1568 / 192 | 0 |
| distribute | 3004 / 177 | 11397 / 390 | 3569 / 192 | 3569 / 192 | 0 |
| scan-rows | 3123 / 2520 | 1074 / 438 | 463 / 223 | 463 / 223 | 0 |
| digest | 4152 / 0 | 508 / 190 | 105 / 22 | 105 / 22 | 0 |
| tagged | 4152 / 0 | 1401 / 319 | 503 / 129 | 294 / 69 | -209 |
| odd-totals | 1000 / 0 | 5821 / 545 | 3028 / 334 | 2987 / 331 | -41 |
| filter-pair | 1064 / 0 | 26031 / 684 | 25951 / 879 | 25951 / 879 | 0 |
| scaled | 1000 / 136 | 1818 / 450 | 580 / 145 | 580 / 145 | 0 |
| buckets | 1000 / 100 | 5226 / 398 | 1644 / 142 | 1644 / 142 | 0 |
| tariff | 5000 / 0 | 438 / 223 | 93 / 52 | 93 / 52 | 0 |
| score | 5144 / 0 | 704 / 301 | 507 / 140 | 507 / 140 | 0 |

The array suite rejected 1,392 mutants. Unrolling removed the loop
checks on the new `tagged` path. The original loop remains in
the equality to the source.

### MulDiv

Both `muldiv` and `muldiv-plain` compile to the same code. The first
three comparisons ran for each source, the last two for `muldiv`.

| Comparison | Calls / reverts | solc gas / B | Before gas / B | After gas / B |
|---|---:|---:|---:|---:|
| MulDiv, arbitrary | 5000 / 719 | 513 / 206 | 371 / 152 | 359 / 147 |
| MulDiv, capped factors | 5000 / 3 | 306 / 206 | 150 / 152 | 147 / 147 |
| MulDiv, capped divisor | 5000 / 4998 | 280 / 206 | 98 / 152 | 95 / 147 |
| MulDivYul, arbitrary | 5000 / 719 | 373 / 147 | 371 / 152 | 359 / 147 |
| MulDivYul, capped factors | 5000 / 3 | 164 / 147 | 150 / 152 | 147 / 147 |

Across the six kernels, externalLinearK, the 17 array rows, the two
ext4 rows, all six BabyJubJub rows and all eight MulDiv comparisons,
`evmrun diff ... each` found 69,102 cheaper calls and zero dearer
ones in 151,317 comparisons. These counts include repeated inputs
when the Makefile tests multiple implementations. All nine changed
repository runtimes got smaller. The e-7a Merkle example rows,
held-out regression table and remaining losses in `make check` still
apply, except for BabyJubJub key, now 1.072 times solc. In particular
the held-out rpow and both plain SPHINCS versions still lose.

### Proof coverage

The six STARK kernels, externalLinearK, STWO hash2 and plain SPHINCS
have source `Runs` theorems on arbitrary calls with only
`[propext, Quot.sound]`. The two unchanged bar programs have identical
IR, facts, plan and runtime on both builds. STWO hash2 refused 13 fact
mutations. Plain SPHINCS refused 13 call mutations and 42 fact
mutations. Its layout lacks the default `back` mutation, so the
required call cases were `return argument result`. The six STARK
kernels refused 937 mutations per build. In additional tests, changing
the retained word from 123 to 124 failed both entry and step, and
exchanging the two outputs of `tagged` failed kernel reduction.

The theorems relate particular bytes to the Lean source in Adder's
EVM and hash model. They leave equivalence to solc, gas, the actual
Keccak implementation and protocol security outside the proof.
Neither the model nor the per-call samples establish a universal gas
bound for every program and input. Refusal counts
depend on the surviving checks. The only library edits are in
`GenArr.lean` and `Rewrite.lean`. The trusted files, `Check.lean` and
`src/words.rs` have no diff against `74cfd70`.

### Poseidon2 example

Each row matched the solc harness (28,235 gas / 4,334 bytes) on
5,000 calls. The two versions within a row have identical bytes.
Raw output has the Rust lift check and revm comparison. The Lean
counterparts have separate bytes, a `Returns` theorem with
`[propext, Quot.sound]` and both code and fact tamper checks.
They are the same programs and commands as in the e-7a examples.

| Program | Before gas / B | After gas / B |
|---|---:|---:|
| hash2, raw flat | 12881 / 6350 | 12881 / 6350 |
| hash2, raw loop | 17246 / 3863 | 17246 / 3863 |
| hash2, Lean flat | 12926 / 6351 | 12926 / 6351 |
| hash2, Lean loop | 17642 / 3872 | 17642 / 3872 |

### Resource limits and recovery

**The sampled group peak exceeded the 5,000 MiB limit by 16.89 MiB.**
The individual peak was 4,129.67 MiB against 4,500. The watcher
sampled process groups and descendants with `ps`, combining concurrent
Belgrade jobs. It stopped three groups with exit 137 when a second
Lean probe overlapped a growing SPHINCS proof and artifact discovery.
The original 4,400 / 4,900 MiB stop thresholds and 50 ms sleep left
too little margin. I reduced them to 4,250 / 4,550 MiB with 20 ms
between samples and serialized the remaining heavy jobs. Sampling
can detect an overshoot only after it happens. RSS in each row includes
overlapping watched jobs.

The interrupted discovery resumed at examples/imt. Its comparison
reported changes in both MulDiv forms. They were regenerated, checked
and committed in `e6d2eb9` after the first seven layouts in `67db3f2`.
The interrupted scratch mutations passed on retry. The SPHINCS call
mutants had already passed before the interruption. The subsequent
proof build exposed an old two-field Env constructor in the copied
artifact. Regenerating the local proof with the current generator
fixed it. STWO generation initially exited 139 with the sibling's
compiled modules. Rebuilding the three source modules in scratch and
using `lean -s 65536` succeeded. One baseline proof invocation failed
during a concurrent library rebuild. Replaying the remaining kernels
after that build completed succeeded.

| Job | Status | Seconds | Process MiB | Group MiB |
|---|---|---:|---:|---:|
| Six baseline layouts | passed | 189.01 | 2450.50 | 4668.23 |
| Baseline comparisons and costs | passed | 2.90 | 591.06 | 616.33 |
| First baseline proof run | three complete, then missing olean | 39.41 | 1671.34 | 2483.48 |
| Remaining three baseline proofs | passed | 77.24 | 2871.69 | 4384.92 |
| Six final layouts | passed | 206.84 | 2162.80 | 3730.28 |
| Final comparisons and costs | passed | 2.91 | 950.30 | 1609.81 |
| merkleK and sortK proofs | passed | 18.61 | 1536.53 | 1923.20 |
| selectorsK proof | passed | 17.86 | 1799.94 | 4259.12 |
| Six old/new comparisons | passed | 1.50 | 400.89 | 748.92 |
| Goldilocks3 constraintsK before | refused | 163.19 | 472.08 | 499.39 |
| Goldilocks3 constraintsK after | refused | 158.65 | 2871.69 | 4385.09 |
| Goldilocks3 oodsK before | refused | 258.83 | 2380.38 | 3314.58 |
| Goldilocks3 oodsK after | refused | 259.02 | 2531.48 | 4102.94 |
| Goldilocks3 source proofs | passed | 58.43 | 2450.58 | 3785.05 |
| STWO and plain SPHINCS before | passed | 271.16 | 2380.70 | 3314.58 |
| STWO and plain SPHINCS after | passed | 386.58 | 3379.78 | 4493.33 |
| externalLinearK baseline proof | passed | 22.79 | 1928.00 | 4668.72 |
| externalLinearK final proof | passed | 23.37 | 1918.30 | 4482.08 |
| Scheduling in isolation | passed | 24.96 | 1088.91 | 2695.69 |
| First STWO generation | exit 139 | 0.94 | 1336.86 | 2239.61 |
| STWO hash2 proof and mutants | passed | 66.51 | 3379.78 | 4498.30 |
| Array comparisons | passed | 36.20 | 2209.30 | 3260.36 |
| Artifact discovery | RSS kill | 985.42 | 4129.67 | 5012.08 |
| Plain SPHINCS first proof build | RSS kill | 146.92 | 4129.67 | 5012.08 |
| New mutation checks | RSS kill | 1.00 | 3325.92 | 5016.89 |
| New mutation checks on retry | passed | 1.96 | 1447.27 | 1508.12 |
| Remaining artifact discovery | two changes found | 742.99 | 1581.19 | 1978.39 |
| MulDiv regeneration and checks | passed | 29.98 | 1511.39 | 2044.02 |
| Plain SPHINCS regeneration and facts | passed | 73.49 | 3915.12 | 3987.69 |
| Raw Poseidon2 hash2 | passed | 413.55 | 958.66 | 965.25 |
| Lean Poseidon2 hash2 | passed | 817.82 | 2354.67 | 2361.30 |
| `make test` | 151 passed | 3.98 | 120.31 | 205.47 |
| `make check CHECK_JOBS=1 LEAN_NUM_THREADS=2` | 18 passed | 117.49 | 1302.66 | 1368.16 |
| `make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2` | byte-identical | 1203.45 | 2215.05 | 2587.81 |
| `make heldout LEAN_NUM_THREADS=2` | 6 passed | 41.96 | 1719.06 | 3302.58 |

The final check completed 818,592 comparisons with 138,387 reverts.
The held-out run completed 60,826 with 10,809 reverts. The full
optimizer rerun followed the last artifact commit `e6d2eb9`.

### Reproduction

The following commands use Bash in Belgrade. The scripts and probes
under `$D` are local to this run. The e-7a section gives the setup for
the six local held-out packages and the sources of the two Poseidon2
programs. The sibling supplies read-only input files. The baseline
compiler was copied before editing. The watchdog sets two Cargo build
jobs in addition to the exports below. Run the jobs sequentially.

```bash
export LEAN_NUM_THREADS=2 CHECK_JOBS=1 RERUN_JOBS=2
export D=/tmp/adder-dx/e7b
export H=/Users/smstack/conductor/workspaces/adder/port-au-prince/.context/heldout
export S="$H/stark128"
watch_run() { perl "$D/watch.pl" "$@"; }
# At 74cfd70
watch_run base make build
cp target/release/adder "$D/base"
mkdir -p "$D/old"
git archive 74cfd70 examples tests | tar -xf - -C "$D/old"
# With the new sources
watch_run rebuild cargo build --release --workspace
(cd formal && watch_run library lake build Adder.GenArr)
watch_run gsrc bash "$D/gsrc"
watch_run sources bash "$D/run" src before
for side in before after; do
  watch_run "layout-$side" bash "$D/run" build "$side"
  watch_run "gas-$side" bash "$D/run" gas "$side"
  watch_run "proof-$side" bash "$D/run" proof "$side"
  watch_run "more-$side" bash "$D/more" "$side"
  watch_run "extra-$side" bash "$D/extra" "$side"
  watch_run "xproof-$side" bash "$D/xproof" "$side"
  compiler=target/release/adder
  if [[ $side == before ]]; then compiler="$D/base"; fi
  for k in constraintsK oodsK; do
    watch_run "$side-$k" "$compiler" lean "$S/e5e/out/goldilocks3-$k.graph" \
      "$D/$side" "goldilocks3-$k" --shapes 0 --beam 3 --again 0 --swap 6 --places 16
  done
done
watch_run core-each bash "$D/core-each"
watch_run ablate bash "$D/ablate"
watch_run external-each target/release/evmrun diff "$D"/{before,after}/externalLinearK.hex 0 0 00000000 "in:$H/stwo/e4/states.txt" each
watch_run stwo2 bash "$D/checkstwo"
watch_run plain4 bash "$D/plainregen"
watch_run plain bash "$D/plain"
watch_run probes bash "$D/probe" slots four five
watch_run mutations2 bash "$D/mutations"
watch_run arrays-final bash "$D/arr"
watch_run ext4 bash "$D/changed" examples/algebra/artifacts/ext4.hex
watch_run baby bash "$D/changed" examples/babyjubjub/artifacts/*.hex
watch_run mulgas bash "$D/compare" examples/math/artifacts/muldiv{,-plain}.hex
watch_run math bash "$D/math"
watch_run hashbench bash "$D/hashbench"
watch_run paircheck bash "$D/paircheck"
watch_run finaltest make test
watch_run finalcheck make check CHECK_JOBS=1 LEAN_NUM_THREADS=2
watch_run rerun make rerun RERUN_JOBS=2 LEAN_NUM_THREADS=2
watch_run heldout make heldout LEAN_NUM_THREADS=2
git diff 74cfd70 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean
git diff -U0 74cfd70 HEAD -- src formal tests examples | grep -E '^\+.*\b(sorry|axiom|native_decide)\b'
```

The layout and proof scripts use the following invocations. Here `A` is
the selected compiler, `E` is `target/release/evmrun`, `L` is Lean 4.33,
`k` is the source name, `b` is the input stem and `f` is the output
stem under `$D/before` or `$D/after`. Run the generators in `$D` with
the paths from `$D/env`. The two known Goldilocks3 refusals above
exit 1. The six completed probes use `v2-` for Fr255 and `goldilocks3-`
for Goldilocks3. Use `e5c/out` for trees and sort, `e5e/out` for
selectors and OODS.

```bash
"$A" lean "$b.graph" "$side" "$id" --places 22 --beam 8 --shapes 0 --again 1 --swap 8
# sortK
"$A" lean "$b.graph" "$side" "$id" --shapes 0 --beam 3 --again 0 --swap 6
# selectorsK and oodsK
"$A" lean "$b.graph" "$side" "$id" --shapes 0 --beam 3 --again 0 --swap 6 --places 16
# Trees use $b.ok.txt and $b.bad.txt, selectors and OODS use $k{ok,bad}.txt
"$E" diff "$b.sol.hex" "$f.hex" 0 0 00000000 "in:$input"
"$E" cost "$f.hex" "$f.gas" 0 0 00000000 "in:$f.txt" path:any
"$E" diff "$S/e5c/baseline/out-r500/Fixed.sol/Sort.json" "$side/v2-sortK.hex" \
  17 3000 "$(cast sig 'sort(uint256[17])' | cut -c3-)" "in:$S/e5c/out/seq.txt"
"$L" --run "Gen$k.lean" structured "${k}Artifact" "$f".{hex,facts,plan,low} "${k}Artifact.lean"
"$L" -o "${k}Artifact.olean" "${k}Artifact.lean"
"$L" "${k}Check.lean"
"$L" --run "Gen$k.lean" tamper "${k}Tamper" "${k}Artifact" "$f".{hex,facts,plan,low} "${k}Tamper.lean"
"$L" "${k}Tamper.lean"
"$A" lean "$H/stwo/e4/externalLinearK.graph" "$side" externalLinearK --shapes 0 --beam 3 --again 0
"$E" diff "$H/stwo/e4/externalLinearK.base.hex" "$side/externalLinearK.hex" 0 0 00000000 "in:$H/stwo/e4/states.txt"
"$A" lean "$H/stwo/out/hash2.graph" "$side" stwo
"$A" lean "$ROOT/.context/heldout/sphincs-plain/out/verify-upto.graph" "$side" sphincs
```

## e-6c — Array versions and production Goldilocks3 components

**Resource record.** Peak process RSS was 7,863 MiB during the
capacity-proof experiment `tryTable`. Peak single-command group RSS
was 8,974 MiB in `gateCheck`. The largest sampled combined total was
10,378 MiB during `gateRerun`. There were no watchdog kills. Three
development runs were stopped manually.
The first two production searches were still spending time in bounds
search. The three-turn proof used a single definitional reduction for
the entire unrolled outcome. No 12,000 MiB process retry was used.

| Stopped run in `$D/runs.txt` | Seconds | Peak process / group MiB |
|---|---:|---:|
| `probegoldilocks3oodsK` | 84.2 | 22 / 22 |
| `probegoldilocks3constraintsK` | 16.5 | 21 / 21 |
| `dynPf`, three turns of shrink | 35.8 | 6,947 / 6,997 |

An earlier OODS module reached 7,827 / 7,827 MiB. A different module
timed out elaborating `run` after 156.2 s at 2,018 / 2,018 MiB.
Both completed after splitting the proof and restricting elaboration.
The watchdog samples process trees every 100 ms. Use
`D=/tmp/adder-dx/e6c`, `LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4`
and `perl "$D/watch.pl" LABEL COMMAND ...` for the commands below.
A second lane uses `aux.pl` with a 3,857 MiB group limit. During the
full replay `lane.pl` also watches the concurrent processes. Each line
of `$D/runs.txt` gives elapsed time and sampled maxima.

### What the compiler and checker accept

Wave 2 was merged with `git merge --no-ff 32fefd5` in `a2b32ee`.
`cargo test` and `cd formal && lake build` passed after the merge.
`git diff --numstat d64e9f1 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
shows no changes to the three core files and +11/−2 for Check.
`aroot` follows the true arm of an explicitly checked literal one.
`commonSize` relates two independent allocations whose length is the
same earlier node. The proofs in Region establish length equality only.
Ownership and disjointness still have to be established separately.
`cd formal && lake env lean "$D/Boundary.lean"` printed only
`[propext, Quot.sound]` for `aroot_len`, `sameLen_sound`,
`Snapshot.copy_to`, `floop_layout`, `WordCopy.reclaim_turn` and
`WordCopy.slide_turn`. Both private component mutation suites
rejected four substituted lengths each (`grep -c 'Refused: commonSize'
Mutantgoldilocks3*.lean`).

The simplifier projects reads and lengths through choices of distinct
arrays and can resolve a test of a fixed allocation's emptiness. A store
whose source still has readers can replay an allocation with up to 32
writes. For computed loop results, bulk copies and longer chains it
allocates a second region of the same length and emits an inline
forward copy. A layout retry detaches
shared arguments to destructive top-level loops and calls. Read-only
arguments and last uses need no copy. The rewrite check compares array
values, all arguments and the failure projection of each application.
The lower proof checks source before destination, exact byte count, the
empty branch, displacement, read, write, stride and jump targets against
the actual code. `Snapshot.copy_to` uses `WordCopy.back`. A ghost
caller frame preserves unrelated regions across nested loops.

The wide-stack fallback uses temporary spill slots if stack shuffling
cannot reach a required arrangement. Bounds search indexes premises by
the coefficients they can cancel. Unsuccessful searches retain guards.
`--turn-jumps 1` forces branch layout for word choices in a turn.
`GenArr` mode `modules` cuts at declaration boundaries and limits the
number of instruction table pieces per module. Local irreducibility
keeps elaboration from interpreting the whole graph. The kernel checks
the generated certificates, and the final import exposes `runs`.

### Production executions

In the first three rows run `make -C tests/array versions`. The target
uses `evmrun diff` and `cost` on the same inputs. For the last two rows
use the private component commands below. Gas is the measured mean over
all inputs including reverts. The ratio is Adder divided by Solidity.

| Kernel | Matches | Reverts | Bytes Adder / solc | Gas Adder / solc | Ratio |
|---|---:|---:|---:|---:|---:|
| shrink | 1,000 | 0 | 85 / 440 | 279 / 1,717 | 0.163× |
| snapshot | 1,384 | 0 | 127 / 535 | 343 / 1,722 | 0.200× |
| forkBuffer | 1,000 | 0 | 237 / 528 | 3,660 / 13,015 | 0.281× |
| Goldilocks3 constraintsK | 153 | 0 | 18,789 / 6,030 | 189,922 / 185,297 | 1.025× |
| Goldilocks3 oodsK | 53 | 51 | 30,092 / 9,762 | 409,871 / 360,384 | 1.137× |

All five cost traces agree. The isolated OODS runtime exceeds the
24,576 B deployment limit by 5,516 B. A revm execution of supplied
runtime bytes does not demonstrate deployment. The constraints harness
returns the hash of the Solidity constraint vector. Its inputs include
53 cases derived from the OODS inputs plus 100 seeded vectors. The
OODS harness calls the Solidity routine on the 53 unit cases.

The three in-tree theorems are in `Arr.Statements`. Run
`make -C tests/array check` and count `decide +kernel` in
`formal/Arr/{Shrink,Snapshot,ForkBuffer}Artifact.lean` and `Refused:`
in the corresponding generated `formal/*Tamper.lean` under that directory.
The mutations include a false length bound, a different initializer, exchanged
alternatives, overlapping copies, bad instructions, and a suspended
array restored to the wrong slot.

### Private reproduction and limits

Under `.context/heldout/stark128/e6c` with `ROOT` the repository root,
the Fr255 copy checks zero before calling `modexpWord` and propagates
failure. The originals were left untouched. The production compiler
uses the exported graphs directly.

```bash
bash export.sh Constants Field Oods Fri Verifier Probes v2-verifyK v2-entry \
  GConstants GField GOods GFri GVerifier GApi GProbes goldilocks3-verifyK \
  goldilocks3-entry goldilocks3-constraintsK goldilocks3-oodsK
wc -l out/*.graph
bash probe.sh v2verifyK v2entry goldilocks3verifyK goldilocks3entry
bash probe.sh goldilocks3constraintsK
"$ROOT/target/release/adder" lean out/goldilocks3oodsK.graph out goldilocks3oodsK \
  --shapes 0 --beam 3 --again 0 --swap 6 --places 9 --turn-jumps 1
ruby baseline.rb
for k in constraintsK oodsK; do
  bash indexed.sh "$k"
  "$ROOT/target/release/evmrun" diff out/$k.sol.hex out/goldilocks3$k.hex 0 0 00000000 in:out/$k.txt
  "$ROOT/target/release/evmrun" cost out/goldilocks3$k.hex out/goldilocks3$k.gas 0 0 00000000 in:out/$k.txt path:any
done
```

| Source | Graph lines | Outcome s | Process / group MiB | Export s | First layout refusal, body / node |
|---|---:|---:|---:|---:|---|
| Fr255 verifyK | 4,099 | 36.8 | 2,332 / 2,332 | 0.9 | 64 / 209 |
| Fr255 entry | 4,300 | 77.5 | 2,702 / 2,702 | 1.0 | 66 / 209 |
| Goldilocks3 verifyK | 13,463 | 113.5 | 4,168 / 4,168 | 1.2 | 91 / 326 |
| Goldilocks3 entry | 13,674 | 218.2 | 5,105 / 5,105 | 1.1 | 93 / 326 |
| Goldilocks3 constraintsK | 5,082 | 8.0 | 2,117 / 2,117 | 0.9 | built |
| Goldilocks3 oodsK | 7,178 | 19.7 | 2,535 / 2,535 | 0.9 | built |

All six source `.outcome` theorems and the five completed bytecode
theorems use only `[propext, Quot.sound]`. The proofs are relative to
the EVM and abstract chain functions in Lean. They do not prove gas,
the Solidity implementation, cryptographic correctness or consensus
deployment limits.

### What a turn can preserve

`floop_layout` in ArrLoop indexes the environment by the logical state
and remaining count. Bounds survive physical layout changes by
`BoundsHold.relayout`. A successful continuation must present a valid
head or exit under the **next** environment. A failed turn must prove
the revert. The existing constant-layout proof specializes this rule.

In Reopen, `handoff` checks the ordered identities of all the next
array parameters against the body outputs. A packed object has a
header followed by exactly its current payload. `reclaim_turn`
establishes the next `AState` given two checked batches of transfers,
including reordered or duplicated sources. `slide_turn` takes one batch
if every destination is at or below its source. Each earlier destination
ends before the next source. `Moves.stay` discharges a transfer in place
without a write. Both proofs reconstruct the address and length tags,
check the array bounds, and reserve dirty memory above the live prefix.
`cd formal && lake build` checks these theorems, their axiom lists and
negative cases for swapped identities, missing descriptors, overlap
and address overflow in WordCopyTest.

These lemmas do not supply the compiler's transfer instructions. The
current array emitter still gives each carried argument a fixed slot.
The source output of the first changing slot has no input root in any
of the four full graphs in the table above. In particular, the FRI turn
in Fr255 returns three newly allocated arrays, with one initially
empty, and Goldilocks3 returns two. In the private directory,
`ruby shape.rb v2verifyK v2entry goldilocks3verifyK goldilocks3entry`
counts 8 allocations in each Fr255 body with 22 of 25 output slots
unchanged, and 7 allocations in each Goldilocks3 body with 26 of 28
unchanged. The packed layout can put the stable slots first. The
`bindArrays` test checks the correspondence with logical parameters,
including when the first logical output is last in physical memory.
`Fit.adj` ties each base to the preceding capacity. Relabeling the
old regions would leave the wrong lengths and could make two live
buffers overlap.

`shrink` uses a checked expansion of two turns with runtime lengths.
`snapshot` selects scalar observations of two arrays. Both work without
a runtime relocation. General dynamic allocation in a counted body
requires emitted headers and initialization, a tail pointer available
to scratch users, and matching transfers for the changing results at
the back edge. The production `GenArr` path still constructs a fixed
environment for `astep_transfer`. Arbitrary escaping array choices and
fresh loop or function returns remain unsupported. No production
bytecode, `Runs`, size, full fixture comparison, gas or opcode profile
is available for either full verifier. The e-6b experimental results
do not enter the bar.

### Proof and replay measurements

| Kernel | Proof modules | Proof s | Process / group MiB | Kernel decisions | Mutants refused |
|---|---:|---:|---:|---:|---:|
| shrink | 1 | 1.7 | 1,518 / 1,573 | 28 | 34 |
| snapshot | 1 | 1.6 | 1,378 / 1,432 | 44 | 55 |
| forkBuffer | 1 | 2.3 | 1,412 / 1,466 | 63 | 130 |
| Goldilocks3 constraintsK | 13 | 119.5 | 2,173 / 2,173 | 560 | 196 |
| Goldilocks3 oodsK | 20 | 196.4 | 2,405 / 2,405 | 821 | 244 |

The first three times are separate `lake env lean Arr/<Name>Artifact.lean`
runs in `tests/array/formal`. The source statement wrappers are checked
in `make -C tests/array check`. The last two sum watched Lean module
times and the source statement check in `bash indexed.sh <name>`.
The peak is the largest individual module or statement check.
`indexed.sh` uses a 155,000-byte target and `lean -s 65536`.
It sets synchronous elaboration and raises the heartbeat and recursion
limits on the generated mutation tests. Proof
generation took 3.2 and 5.0 s respectively. Generation and checking
of the mutants took 3.0 + 8.5 s and 4.9 + 12.4 s. The split generator
uses a checked node projection to identify a capacity rather than
reducing the entire graph for each allocation. In OODS, part 12 went
from 76.8 s and 7,443 MiB to 8.5 s and 1,828 MiB.

In the private directory the counts can be recomputed with

```bash
for k in constraintsK oodsK; do
  grep -c 'Refused:' "Mutantgoldilocks3$k.lean"
  while read m; do cat "$m.lean"; done <"Indexedgoldilocks3$k.modules" | grep -c 'decide +kernel'
done
bash split.sh
```

The split uses successful calls only. Both components lost gas on
every input. The two successful OODS calls averaged 417,505 versus
367,188 gas. For OODS the Solidity split reported 9,927,948 computing
gas, exceeding its measured total, so its attribution is unusable.

| Adder runtime | Calls | Computing | Required copies | SWAP, POP and other copies | Branches and loops |
|---|---:|---:|---:|---:|---:|
| constraintsK | 153 | 75,443 | 65,832 | 43,868 | 4,779 |
| oodsK | 2 | 167,023 | 148,555 | 90,169 | 11,758 |

### Regression record

With the environment above, the watched commands were

```bash
make test
make check CHECK_JOBS=2 LEAN_NUM_THREADS=3
make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3
make heldout LEAN_NUM_THREADS=3 HELDOUT="$(echo .context/heldout/{arrays,draw,imt-do,rpow,sphincs-plain-row1,sphincs-plain})"
```

The last line uses Bash and lists all six directories with a `check`
target. The separate `stark128` Makefile has no such target.
The suite passed in 12.9, 619.1, 888.3 and 172.6 s respectively,
with process / group peaks in MiB of 904 / 990, 3,020 / 8,974,
2,182 / 3,697 and 3,011 / 4,914. The repository check covered
18 directories. The held-out suites compared 60,826 calls
(`awk '/inputs agree/{n+=$1}END{print n}' "$D/gateHeld.log"`).

The full replay initially exposed changes to the metadata of
`sort-unique` and `odd-totals`. After correcting dead-choice pruning
and replaying both with their Makefile options, the final diff was
empty. After the capacity proof, single-pass move and long-chain
changes the affected checks were repeated separately.

| Command | Result | Seconds | Peak process / group MiB |
|---|---|---:|---:|
| `make test` | 158 tests passed | 15.1 | 858 / 1,500 |
| `cd formal && lake build` | 49 jobs passed | 9.0 | 1,304 / 1,365 |
| `make -C tests/array check` | 1,750 mutants refused | 72.8 | 1,999 / 5,143 |
| `make rerun DIRS=tests/array RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical | 219.0 | 1,091 / 1,102 |

The array count comes from
`grep -c 'Refused:' tests/array/formal/*Tamper.lean | awk -F: '{s+=$2}END{print s}'`.
In the private directory `bash again.sh` compares the replay of each
Goldilocks3 component to the inputs of the proof using `cmp` on
`.hex .facts .plan .low .gas .rewrite .ir`. All fourteen files were identical.
The release compiler took 30.4 s at 2,656 / 2,656 MiB for constraintsK
and 75.2 s at 2,881 / 2,881 MiB for oodsK. `bash recheck.sh` replayed
the two differential suites and both cost checks. Their output matched
the previous measurements exactly. `bash limits.sh v2verifyK v2entry
goldilocks3verifyK goldilocks3entry` reproduced the four refusals.

## e-6d — Production loop relocation and full verifier measurements

**Stops and RSS.** Thirteen watchdog terminations, one signal 11 exit and fifteen manually
stopped processes were logged. The largest sample was 8,257 MiB for
one process and 8,301 MiB for its group during the compact proof
prototype. The 100 ms sampling interval allowed overshoot of the 8,000
MiB kill threshold. No 12,000 MiB retry was used. The group limit
was 12,000 MiB. A separate queued Gselect attempt was cancelled before
execution. The Gselect and constructor searches later succeeded.
An early scratch run briefly overlapped the four-job replay with an
extra compiler process. The subsequent full replay used four compiler jobs. During overlapping work each of the two watch groups had a
6,000 MiB ceiling.
The peaks are maxima per watched group. Separate logs do not
provide an exact simultaneous aggregate.

| Stopped command labels in `$D/runs.txt` | Cause | Peak process / group MiB |
|---|---|---:|
| pa, pb, pd, pe, pg, pj | watchdog during kernel reduction | 8,257 / 8,301 |
| altGuctor | additional 3,000 MiB concurrent run cap | 3,012 / 3,012 |
| pm, pn, pr, ps1, ps2, ps3, ps4, ps7 | stopped large proof reductions | 5,368 / 5,422 |
| probegoldilocks3verifyK | stopped search | 5,229 / 5,229 |
| probeFu11, probeFu10 | stopped long searches | 29 / 29 |
| turnA, turnE, turnI, turnJ | stopped large loop proof attempts | 6,807 / 6,861 |
| skipRflCfg | 6,000 MiB concurrent run cap | 6,060 / 6,060 |
| deeperCfg | shared source link, 6,000 MiB group cap | 6,012 / 6,012 |
| sel1, sel2, testSel | literal width reduction, 6,000 MiB group cap | 5,970 / 6,027 |
| endCheck | retained concurrent group cap during solo check | 1,763 / 6,122 |
| genPGverify | signal 11, retry reached a checker refusal | 1,485 / 1,485 |

The compact proof splits execution into individual straight
stretches and isolates the two subtractions in the shrinking count.
All measurements here use the production Rust compiler. No full
verifier bytecode theorem was obtained. The gas rows remain outside
the proved results.

### Layout and proof boundary

`src/arrays.rs` passes the current end and the frame floor as extra
columns of a dynamic loop. A reserve writes a length header and uses
CODECOPY beyond the end of code to clear the payload, including when
that memory was dirty on entry. A zero-length buffer has a header.
The loop keeps unchanged descriptors in place. For a sequence of
fresh local allocations in increasing order it slides headers and
payloads down directly. Other changes, including an unequal-length
swap, first stage the payloads above the high-water mark. Data
dependencies fence destructive transfers behind the turn's last
observations. The next turn reuses the tail. Array elements still use
inline MLOAD and MSTORE, with bounds checks where necessary.

Large layouts can share the forward copy body. `TRANSFER` names the
destination and site count. The checked instruction trace includes
the exact continuation PC. The proof of `stageTransfer` accounts for
the first pass writing a header and copying only the payload.
`HeapRegion` proves allocation over a dirty tail and transports checked
lengths across versions and snapshots. A loop may also borrow
immutable words parked at known memory offsets. The generator checks
the offset and the source before accepting the exit view. The
count-prefixed result option has a separately checked RETURN epilogue.
No change to `Lang.lean`, `Plain.lean`, `Evm.lean` or `Check.lean` was needed.

`Arr.compact_bytecode` is a full `Runs` theorem about the 237-byte
production result. The decoder certificate comes from GenArr.
The countdown and loop invariant are written by hand in
`Arr/CompactArtifact.lean`, including the empty initial buffer, dirty
tail, guarded access and downward transfer. After peeling the first turn the proof uses
`floop_layout`, `WordCopy.slide_turn` and `columns_ok` to reopen the
scheduled columns. Generating that invariant automatically for
arbitrary bodies remains open.

For scalar functions, `set_option adder.scalarFrames true` omits the
array pass-through arguments. The Goldilocks3 copy marks ten scalar
helpers with `@[plain_fn]`. Nine appear as `FN` in `out/PG28.plan`.
The allocator can park values across calls when the retained bodies
pass its instruction filter. The checked call transfers
`aenter_transfer` and `aback_transfer` track borrowed memory by
offset and restore hidden caller regions. The layout search can prefer
a candidate within EIP-170 when the incumbent is too large.
`literalGuard_to` uses the region rule for a comparison of two
literals when the resulting bit protects a store.

`Select.run_to` checks arithmetic selection of a scalar. The mask,
difference and product have local tags which must be consumed before
the next ordinary segment. Generalizing the modular sum lemma over
the word width avoided reducing the 256-bit constant in the proof.
`WordCopy.extend_ok` checks stack and memory tags against the
retained prefix. It transports the live regions, suspended arrays
and dirty-tail reservation into the new layout. A pointer to the
cursor remains valid, a pointer past it is rejected. The generator
uses `open_local` for a body allocation. Its new capacity is the
current turn's length denotation. Both the size bound and the live
prefix are proof obligations.

### Reproduction

Run from the root on the local held-out checkout. The watcher records
seconds and the process and group RSS in MiB. Command
labels below identify the corresponding rows in `runs.txt`.

```sh
export D=/tmp/adder-dx/e6d R=$PWD S=$PWD/.context/heldout/stark128
export H=$S/e6d LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
w() { perl "$D/watch.pl" "$@"; }
perl "$D/soloB.pl" endTest make test
perl "$D/soloB.pl" endRerun make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3
w soloCheck make check CHECK_JOBS=2 LEAN_NUM_THREADS=3
MAKEFILES="$H/Heldout.mk" w endHeld make heldout LEAN_NUM_THREADS=3
(cd tests/array/formal && w testLocal3 sh -c 'lake build Arr.Statements Adder.GenArr && lake env lean RelocationTamper.lean')
(cd tests/array/formal && w layout lake env lean --run Gen.lean compact relocation Arr.CompactArtifact ../artifacts/compact.hex Arr/CompactLayout.lean)
make -C tests/array compact
(cd "$D/driver" && w both4 bash test)
cd "$H"
. ./env.sh
bash export.sh F27 F24 F24s G28 G26 G26s
bash probe.sh v2verifyK v2entry goldilocks3verifyK goldilocks3entry F27 F24 F24s G28 G26 G26s
bash probe.sh Fu{2,3,4,5,6,7,9,10,11,12} Gu{2,3,4,5,6,7,8,9,10,12,15,20,21}
bash alt.sh Fuctor Fuget Gu11
bash mid.sh Gselect Guctor
bash counted.sh
bash checkedExport.sh G28 G26 G26s Gentry Gverify
bash ten.sh PG28 PG26 PG26s PGentry PGverify
bash replay.sh
ruby audit.rb
ruby pureSuite.rb
bash profile.sh PG28 PG26 PG26s
ruby footprint.rb PG28
bash genPure.sh
w jumpsF27 "$R/target/release/adder" lean out/F27.graph jumps F27 --shapes 0 --beam 1 --again 0 --moves 3 --swap 2 --places 9 --turn-jumps 1
bash localProbe.sh
bash profile.sh F27 F24 F24s G28 G26 G26s
ruby footprint.rb F27 G28
bash gen.sh F27 G28 v2verifyK v2entry goldilocks3verifyK goldilocks3entry
w sitesLast "$L" -s 65536 --run Sites.lean F27 G28
bash sitecheck.sh F27 G28
ruby mut.rb F27 G28
w sitesPure "$L" -s 65536 --run Sites.lean PG28
bash sitecheck.sh PG28
ruby mut.rb PG28
for n in F27 G28 PG28; do w "Mut$n" "$L" -s 65536 "Mut$n.lean"; done
for n in v2verifyK v2entry PGverify PGentry F24 F24s PG26 PG26s; do
  w "sitesFor$n" "$L" -s 65536 --run Sites.lean "$n"
  bash sitecheck.sh "$n"
  ruby mut.rb "$n"
  w "Mut$n" "$L" -s 65536 "Mut$n.lean"
done
```

The private directory contains the configured entry drivers, graph
exports, unit drivers and reference input files. The Fr255 copy
uses the checked zero test and the modexp precompile. The originals
are unchanged. `probe.sh` runs
`target/release/adder lean out/$n.graph out $n --shapes 0 --beam 1 --again 0 --moves 3 --swap 2 --places 9`.
`ten.sh` uses the same command with `--swap 6 --places 10` for shared
Goldilocks3 graphs. For the four variable-response unit drivers `counted.sh` adds
`--counted-return 1`. The G3 getter and constructor used
`bash mid.sh Gselect Guctor` with `--moves 6 --swap 4`.
`gen.sh` invokes Lean with
`--run Gen$n.lean modules Proof$n out/$n.hex out/$n.facts out/$n.plan out/$n.low 155000`.

### Production results

`wc -l out/*.graph` and half the hexadecimal byte count from
`wc -c out/*.hex` give the following sizes for the general graphs.
Elapsed time and RSS are for the Rust layout command.

| Graph | Lines | Runtime B | Seconds | Process / group MiB |
|---|---:|---:|---:|---:|
| v2verifyK | 4,099 | 23,242 | 16.0 | 28 / 28 |
| v2entry | 4,300 | 23,601 | 14.3 | 32 / 32 |
| goldilocks3verifyK | 13,463 | 48,421 | 34.8 | 44 / 44 |
| goldilocks3entry | 13,674 | 49,070 | 32.9 | 45 / 45 |
| PGverify (shared) | 5,428 | 23,283 | 2.8 | 25 / 25 |
| PGentry (shared) | 5,639 | 24,203 | 3.0 | 27 / 27 |

`bash replay.sh` regenerated the six configured entries and the four
general builds that fit the size limit. All ten matched the measured
`.hex`, `.plan`, `.facts` and `.low` files with `cmp`.

`ruby audit.rb` also verifies that the hexadecimal runtimes match
the code literals in the split decoder modules. There are 86
`decide +kernel` checks in each Fr255 decoder and site certificate,
91 in each shared Goldilocks3 certificate except PGentry, which has
92. These counts exclude the negative tests. The same audit counted
65 successes and 76 reverts in the Fr255 references and 144 successes
and 147 reverts in Goldilocks3. The verifier entries account for
3 successes and 43 reverts, and 3 successes and 57 reverts respectively.

The configured entries fix constructor parameters independently of
the proof calldata. `pureSuite.rb` calls `target/release/evmrun call` and
compares status and raw return or revert bytes against the stored
Solidity revm results in `{v2,goldilocks3}/out/revm.txt`. Each row
uses its corresponding configuration. Getters, constructors and
unit cases use separate programs. These are suite totals across
drivers. They do not represent calls to a single deployed contract.

| Fixture set | Entry | Getter | Constructor | Unit | Exact |
|---|---:|---:|---:|---:|---:|
| Fr255 v2 | 46 | 3 | 11 | 81 | 141/141 |
| Goldilocks3 | 60 | 57 | 13 | 161 | 291/291 |

The direct Solidity gas column is carried from e-6b. Execution gas
excludes transaction intrinsic gas, the calldata floor and deployment.
Both general Fr255 runtimes and both shared general Goldilocks3
runtimes fit the 24,576-byte limit. All six configured entries below
fit too. No deployment was attempted.

| Fixture | Runtime B | Gas | Solidity | Ratio | Layout s | MiB proc / group | Outcome s | MiB proc / group |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| F27 | 23,638 | 2,285,394 | 1,057,449 | 2.161× | 14.9 | 28 / 28 | 44.1 | 2438 / 2438 |
| F24 | 23,582 | 2,412,643 | 1,108,831 | 2.176× | 14.9 | 30 / 30 | 44.6 | 2437 / 2437 |
| F24s | 23,582 | 2,699,060 | 1,309,144 | 2.062× | 15.1 | 30 / 30 | 51.7 | 2429 / 2429 |
| G28 | 23,675 | 3,593,695 | 2,272,979 | 1.581× | 3.0 | 26 / 26 | open | — |
| G26 | 23,705 | 3,879,343 | 2,439,632 | 1.590× | 3.0 | 26 / 26 | open | — |
| G26s | 23,705 | 4,075,864 | 2,482,646 | 1.642× | 3.0 | 25 / 25 | open | — |

Outcome seconds cover the configured Lean source theorem in `Cfg$n.lean`.
All three Fr255 `#print axioms run$n.outcome` checks reported `[propext, Quot.sound]`.

For G28, G26 and G26s the table measures PG28, PG26 and PG26s.
`checkedExport.sh` checked `Ap.checked` and compared the resulting
exports byte for byte against all five shared graphs. The shared
source link remains open. The inline G28, G26 and G26s source
theorems checked in 128.5, 133.3 and 132.1 s with 4,485, 4,510 and
4,695 MiB peak process and group RSS. Their oversized inline runtimes
used 3,675,737, 3,961,084 and 4,181,952 gas (`ruby suite.rb`).

The following gas tables use `evmrun split`, `prof` and `stretches` from
`profile.sh`. Each partitions the same total. The tracer accounts for
unused gas returned to the caller after a precompile.

| Fixture | Compute | Needed copies | Other copies | Branches | Calls |
|---|---:|---:|---:|---:|---:|
| F27 | 793,892 | 649,081 | 553,734 | 276,231 | 12,456 |
| F24 | 839,053 | 686,303 | 576,945 | 296,446 | 13,896 |
| F24s | 919,054 | 757,983 | 692,651 | 316,748 | 12,624 |
| G28 | 1,213,883 | 1,035,085 | 951,756 | 275,683 | 117,288 |
| G26 | 1,311,231 | 1,117,643 | 1,026,161 | 296,916 | 127,392 |
| G26s | 1,365,261 | 1,165,727 | 1,088,137 | 337,435 | 119,304 |

| Fixture | Stack | Push | Memory | Arithmetic | Control | Other |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 837,834 | 426,826 | 346,622 | 241,873 | 226,842 | 205,397 |
| F24 | 881,336 | 448,392 | 364,695 | 258,907 | 243,862 | 215,451 |
| F24s | 997,130 | 524,115 | 411,443 | 265,958 | 258,761 | 241,653 |
| G28 | 1,488,480 | 586,240 | 312,438 | 508,530 | 305,092 | 392,915 |
| G26 | 1,605,729 | 632,929 | 338,877 | 548,526 | 329,454 | 423,828 |
| G26s | 1,681,171 | 674,339 | 369,224 | 552,580 | 355,093 | 443,457 |

| KECCAK256 cut | Through 10 | 11–100 | 101–200 | 201–300 | After 300 |
|---|---:|---:|---:|---:|---:|
| F27 | 131,759 | 278,280 | 109,888 | 109,922 | 1,655,545 |
| F24 | 131,472 | 300,988 | 109,701 | 109,667 | 1,760,815 |
| F24s | 131,469 | 300,666 | 109,743 | 109,737 | 2,047,445 |
| G28 | 426,166 | 186,833 | 96,163 | 96,101 | 2,788,432 |
| G26 | 426,235 | 202,705 | 96,035 | 96,017 | 3,058,351 |
| G26s | 426,235 | 200,003 | 96,083 | 95,933 | 3,257,610 |

The post-300 stretch contains most of the execution gas. In the
opcode profile the largest single opcode on both main fixtures is
PUSH2 (325,071 gas on F27 and 325,617 on G28). The two copy categories
together cost 1,202,815 and 1,986,841 gas, respectively. The cuts count
hashes in execution order. They do not identify individual source
functions.

The static footprint is a separate issue. Counting decoded PUSH
instructions with their immediates up to the end of the shared routine
(`ruby footprint.rb F27 G28 PG28`) gives 10,097 B of 20,048 B for F27.
G28 falls from 26,976 B of 47,115 B inline to 10,721 B of 22,011 B
with shared functions. The remaining 3,590 B in F27 and 1,664 B
in G28 lie after the routine.

### Runs and rejection checks

| Kernel | Exact revm cases | Adder / Solidity B | Mean gas Adder / Solidity | Ratio | Bytecode proof |
|---|---:|---:|---:|---:|---|
| compact | 1,000/1,000 | 237 / 424 | 5,122 / 4,848 | 1.057× | Runs |
| filterPair (regenerated) | 1,064/1,064 | 761 / 684 | 24,627 / 26,031 | 0.946× | Runs |
| scratch unequal swap | 256/256 | 351 / 381 | 9,381 / 938 | 10.00× | open |
| scratch packed hash | 256/256 | 129 / 532 | 396 / 1,058 | 0.374× | open |

The changed filterPair layout and proof were replayed by
`make rerun`. The array log of `make check` contains the comparison
from `make -C tests/array workspace` with `17 1000 072310f6 in:out/stop.txt`.
The compact proof has 14 `decide +kernel` lines
(`grep -c 'decide +kernel' tests/array/formal/Arr/Compact{Artifact,Layout}.lean`).
The compact target runs `evmrun diff` against
`baseline/out-r500/Resize.sol/Compact.json` and `evmrun cost` with
`1 1000 4d1bade2`. The cost model agreed over 48,915 turns. Scratch
comparisons use `1 256 b3de648b` in `$D/driver/test`. The command
`testLocal3` checked the compact statement and relocation tests in 11.6 s
at 1,496 / 1,552 MiB. All 65 negative examples in
`tests/array/formal/RelocationTamper.lean` reduced to false, counted
with `grep -c 'false := by decide'`. They cover byte changes as well as
wrong array order, bad displacement, overlap, omitted tail reservation,
snapshot identity, parked offsets, length witnesses and dangling pointers. The source
theorem, the compact bytecode theorem and the checked plugin lemmas
use only `[propext, Quot.sound]`.

The split modules below establish the decoded
instruction table, each reserve block, the copy routine and its
call/return sites. The mutants change decoded instructions or the
shared target. Counts come from `wc -l Sites*.modules` and
`grep -c '^example ' Mut*.lean`. Times sum the per-module watcher rows
from `sitecheck.sh`. RSS is the maximum of those rows.

| Graph | Modules | Calls / reserves / copy bodies | Site s | Process / group MiB | Mutants rejected | Mutant s | Process / group MiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| F27 | 5 | 18 / 46 / 1 | 30.6 | 1131 / 1131 | 187/187 | 1.5 | 474 / 474 |
| F24 | 5 | 18 / 46 / 1 | 31.9 | 1131 / 1131 | 187/187 | 1.6 | 474 / 474 |
| F24s | 5 | 18 / 46 / 1 | 31.9 | 1130 / 1130 | 187/187 | 1.6 | 474 / 474 |
| v2verifyK | 5 | 18 / 46 / 1 | 32.7 | 1111 / 1111 | 187/187 | 1.6 | 474 / 474 |
| v2entry | 5 | 18 / 46 / 1 | 33.6 | 1126 / 1126 | 187/187 | 1.6 | 474 / 474 |
| PG28 | 6 | 16 / 50 / 2 | 37.6 | 1190 / 1190 | 190/190 | 1.8 | 475 / 475 |
| PG26 | 6 | 16 / 50 / 2 | 35.4 | 1212 / 1212 | 190/190 | 1.6 | 474 / 474 |
| PG26s | 6 | 16 / 50 / 2 | 35.6 | 1156 / 1156 | 190/190 | 1.6 | 474 / 474 |
| PGverify | 6 | 16 / 50 / 2 | 36.0 | 1176 / 1176 | 190/190 | 1.6 | 474 / 474 |
| PGentry | 6 | 16 / 50 / 2 | 37.0 | 1214 / 1214 | 190/190 | 1.6 | 475 / 475 |
| G28 | 11 | 16 / 50 / 2 | 71.9 | 1786 / 1786 | 190/190 | 1.6 | 477 / 477 |

The ten size-fitting builds rejected 1,885/1,885 site mutants.
`bash semantics.sh F27 F24 F24s v2verifyK v2entry PG28 PG26 PG26s PGverify PGentry G28`
checks a continuation lemma for every listed allocation and copy
against the same decoder. All 665 lemmas in the ten builds used
`[propext, Quot.sound]` (4.1 s summed, 456 / 456 MiB peak).
Inline G28 added 68 (0.4 s, 457 / 457 MiB). Each proof takes
non-wrapping offsets and a proof of execution from the following
instruction. It derives execution from the block's first instruction.

The configured entries have one further proof for arbitrary calls
that fail an ABI guard. The following commands run in `$H` with
the environment above.

```sh
w gatesDef "$L" -s 65536 -o GateProof.olean GateProof.lean
bash gates.sh F27 F24 F24s PG28 PG26 PG26s
bash abi.sh F27 F24 F24s PG28 PG26 PG26s
bash sourceGate.sh F27 F24 F24s PG28 PG26 PG26s
ruby auditABI.rb
```

| Build | Guard generation and proofs, s | Process / group MiB |
|---|---:|---:|
| F27 | 3.7 | 1402 / 1402 |
| F24 | 3.6 | 1399 / 1399 |
| F24s | 3.9 | 1398 / 1398 |
| PG28 | 5.1 | 1491 / 1491 |
| PG26 | 5.2 | 1487 / 1487 |
| PG26s | 5.3 | 1485 / 1485 |

Each `SourceGate*.lean` proves `runsOnAbiFailure` with
`[propext, Quot.sound]` for the original configured source and
the full byte array under the hypothesis that one of its first
five guards fails. The hypothesis concerns call value, selector,
minimum calldata size, address widths and the offset and length
of the dynamic argument. The proof derives the empty revert on
both sides. Five Fr255 and five Goldilocks3 fixtures meet the
hypothesis. A well-formed ABI call that later fails verification
lies outside this theorem.

`bash gateMut.sh F27 F24 F24s PG28 PG26 PG26s` rejected 150/150
more mutants (2.4 s summed, 475 / 475 MiB peak). For each guard,
the proof rejects a shortened segment, exchanged successors,
another test, altered revert data and a revert on the passing path.

After the ABI guards, the enclosing proof still needs the actual
call operands, branch conditions, bounds, loop invariants,
source-to-layout equivalence and final return or revert path. The fixture results do not certify deployment,
gas, cryptographic correctness or the chain's hash and precompile
implementations.

### Where the end-to-end proof stops

The first failures from `GenArr.main modules` depend on the schedule.
The generator fails closed. The table reports instruction offsets in
the runtime bytes.

| Input | First missing proof |
|---|---|
| F27 and v2verifyK | PC 5104 and 4729 in body 16. The unchecked load of node 34 needs the path fact for test 26. The emitted schedule uses a mask outside that branch. |
| v2entry | PC 2855. SUB consumes a length tag for array 3 and a positive counter. The graph witness expects node 8. |
| F27 with turn jumps | PC 7393 in body 23. The reserve at 7262 succeeds. One side returns the pointer to region 23 and the other returns region 21. The join cannot identify a common address before the next copy. |
| PG28 | PC 8573 in body 48. The reserve at 8493 succeeds. The select for node 40 shares the condition with the following array descriptor selection. |
| PGverify | PC 8181 in body 48. The same unsupported selection of node 40 as PG28. |
| PGentry | No heap size certificate for node 68, the shift of 1 by node 1. |
| Inline G28 | PC 26800. The same unsupported selection of node 40. |

The failed generation attempts used the following resources
(`bash gen.sh F27 v2verifyK v2entry G28`, `bash genPure.sh` and
`bash localProbe.sh`). Seconds measure time to refusal.

| Watch label | Seconds | Process / group MiB |
|---|---:|---:|
| genF27 | 2.8 | 1410 / 1410 |
| genv2verifyK | 2.7 | 1409 / 1409 |
| genv2entry | 2.0 | 1407 / 1407 |
| localF27 | 4.1 | 1410 / 1410 |
| genPG28 | 6.0 | 1488 / 1488 |
| genPGverify | 5.7 | 1492 / 1492 |
| genPGentry | 6.0 | 1520 / 1520 |
| genG28 | 8.3 | 1456 / 1456 |

In F27, `grep '^BG 17 ' out/F27.facts` shows `known:26` on the
index witnesses for arrays 8 and 13. A branch-only bound cannot
justify a speculative load in the parent state. For a changing
layout, the continuation also needs a proof that the selected
descriptor denotes the right array, then a proof of the complete
state after packing it. Automatic composition of this invariant
with the enclosing loop is still missing. No unverified Rust fact
is used as a Lean premise.

The shared Goldilocks3 source link is a separate blocker. With
`adder.scalarFrames true` on the production reader, the matching
configuration (`w matchPG "$L" -s 98304 -o MatchPG.olean MatchPG.lean`)
reached the 5,000,000 heartbeat limit at `whnf` in 253.2 s,
7,196 / 7,196 MiB. The earlier run without that option,
`pureCfg` (`lean -s 65536 Pure.lean`) exhausted 5,000,000
heartbeats in 181.9 s at 6,708 / 6,708 MiB. An alternate reader
experiment (`inlineLessCfg`, `Alt.lean`) stopped at kernel recursion
depth in 87.1 s at 4,030 / 4,030 MiB. The ABI rejection theorem uses the configured source directly,
so it is independent of the full source link.

### Final regression

| Watched label | Result | Seconds | Process / group MiB |
|---|---|---:|---:|
| `endTest` | 165 Rust tests passed | 16.0 | 853 / 1562 |
| `endRerun` | Artifacts identical to the index | 833.0 | 2206 / 3741 |
| `soloCheck` | Passed | 556.9 | 3031 / 8032 |
| `endHeld` | Passed with the local check target below | 163.7 | 3094 / 5204 |

The first `make heldout LEAN_NUM_THREADS=3` exited 2 because the
private stark128 collection has no `check` target. The local
`MAKEFILES="$H/Heldout.mk"` supplies that target only in this
directory. It runs the production fixture comparison
`cd e6d && ruby pureSuite.rb`. All other suites run their own
checks. This leaves the original private Makefiles unchanged.
The unmodified command still needs a target in that checkout.
An earlier check failed on a missing `mergeOk` mutant for
`run-max`. The final check retains that requirement. There are
1,816 negative checks in the array files, including the 65
relocation tests (`grep -h ' = false := by' tests/array/formal/*Tamper.lean | wc -l`).

The replay was compared with the staged versions before the final
proof additions for local allocations. Those additions were checked
by `soloCheck`. The compiler and the checked-in artifacts did not
change after replay. `git diff 0f28b32 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
is empty.

## e-6e — Full source and runtime proofs for F27 and PG28

### Resource limits and stopped runs

Nine watchdog stops. The largest sample was 8,105 MiB for one process,
105 MiB above the requested process cap. Sampling caught that overshoot
on the first source experiment. The normal watcher stopped at a
7,700 MiB threshold to allow for growth between samples. No 12,000 MiB
process retry. Successful jobs peaked at 5,019 MiB per process
(`AllUpPG28`) and 9,541 MiB per group (`endCheck`). These are sampled
maxima per watched command. Separate watch logs do not measure the
simultaneous sum across commands.

| Stopped label in `$D/runs.txt` | Process / group MiB | Reason |
|---|---:|---|
| match | 8,105 / 8,105 | source reduction |
| trace, abs5 | 7,704 / 7,704 and 7,710 / 7,710 | source reduction |
| compactFrame twice | 3,267 / 3,328 and 7,719 / 7,764 | reduced watch and normal watch |
| bound three times | 3,299 / 3,299, 3,287 / 3,287, 3,289 / 3,289 | reduced watch, before factoring the bound proof |
| routeF | 3,715 / 3,715 | reduced watch, before continuation sharing |
| LeadBase | 5,118 / 5,118 | stopped manually after checking a smaller prefix module |
| CardF27 | 1,510 / 1,510 | stopped a superseded final rewrite, then separated the source and kernel equations |

A scratch file concatenation was also stopped after a case-insensitive
filename collision. The corrected hash bridge checked. An unsplit
`PGLead` exited with elaboration errors at 5,358 MiB. Splitting the
prefix and fixing the caller environment for the capacity witness
resolved those errors. The numbers below use successful checks only.

### The two theorems

`CardF27.verified` proves
`∀ cd, Runs cd CardF27.runtime (Outcome.of (runF27 cd))`.
`CardPG28.verified` proves
`∀ cd, Runs cd CardPG28.runtime (Outcome.of (runG28 cd))`.
Each generated module also proves `runs` with the corresponding
`kernel.outcome`. All four print only `[propext, Quot.sound]`.
The theorem includes malformed calls, success and ordered reverts
for the configured Lean entry. It has no fixture or successful-path
hypothesis. The proof links the rewritten graph and its ordered
requirements to the entry, then composes the prefix, loop and exit
continuations. The last module checks the exact `bytesOf` length
and numeral against the machine code used by those continuations.

The model abstracts `Chain.hash` and `Chain.precompile`. It does not
prove the mathematical correctness of those implementations or of the
STARK protocol, equivalence to Solidity on arbitrary inputs, deployment,
gas adequacy, the gas figures or the fixture harness. The two theorems
cover fixed configurations. Other configurations, the general constructor,
getters and individual units have no new full runtime claim here.

### Compiler and proof changes

* Masking now preserves the branch of a load whose unchecked proof
  needs a local condition. The structured emitter can still use a
  checked access where the witness is unavailable.
* A version snapshot records its length at the copy. The graph rewrite
  can factor stores to a common array and index through a scalar choice.
  Checked descriptors, saved capacities and the predicate shared by a
  scalar and array selection retain their own evidence. The heap proof
  also handles powers of two with a bounded exponent. The general
  PG entry probe progressed past allocation 68 to a later instruction
  at PC 8384 in the unspecialized driver.
* The compiler emits explicit fill and prefix-hash operations. The
  proofs check initialized words, truncated prefixes, packed short
  words, clamping, parked values, scratch separation and dirty tails.
  The upper refinement accounts for writes after successful nested
  calls and for the original first failing requirement.
* With `adder.scalarFrames`, the reader proves each retained scalar
  implementation against the function table and abstracts it while
  checking its callers. The source proof reinstantiates the helpers.
  The new `ReadTest` case exercises repeated scalar frames.
* `GenArr.main modules` generates the countdown-buffer proof and
  layout from the kernel, plan and bytes. `make -C tests/array proofs`
  uses the same generator in `buffer` mode. No handwritten proof remains
  in either compact artifact. `MovingModules` allows separately checked
  turn and continuation modules. From the scheduled head, lowered graph
  and bounds, `movingInvariant` derives the fixed prefix, the logical
  invariant and its refresh lemma for a packed suffix of arbitrary
  nonzero arity. F27 uses bounds transported across relocation at slot
  55. PG28 uses a shrinking column bounded by 17 at slot 66. Entry and
  preservation remain proof obligations. Both phases check the actual
  copy instructions, descriptor order, retained memory and failure exits.

**Automation boundary.** The two full proofs use private split drivers
and checked continuation modules. The drivers supply the cut positions,
turn modules, packed-hash and copy schedules and the joins for the first
and recurring turns. These include specialized Lean proofs. The public
generator emits the invariants and final theorems, and the kernel checks
every supplied proof. Automatic discovery and synthesis of all these
continuations for an arbitrary moving loop remains open. Running the
ordinary driver without these inputs stops at PC 17249 on F27 and
PC 16751 on PG28. No private source, generated verifier or proof module
is redistributed in this repository.

### Reproduction and measurements

Run from the workspace root. The drivers and logs are local. Watch
scripts set the same job counts for every invocation. The reduced
watcher is `$D/light.pl`. The earlier configured source imports
`CfgF27` and `SrcPure` come from e-6d.

```sh
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
export R=$PWD D=/tmp/adder-dx/e6e S=$PWD/.context/heldout/stark128
export H=$S/e6e OLD=$S/e6d
cd "$H"
. ./env.sh
bash link.sh MatchPG MatchPGverify MatchPGentry
bash probe.sh F27
perl "$D/watch.pl" alt "$R/target/release/adder" lean out/PG28.graph out PG28 --shapes 0 --beam 1 --again 0 --moves 3 --swap 6 --places 10 --turn-jumps 1
perl "$D/watch.pl" suiteLatest ruby pureSuite.rb
```

`probe.sh F27` runs `target/release/adder lean out/F27.graph out F27 --shapes 0 --beam 1 --again 0 --moves 3 --swap 2 --places 9`.
The watched builds took 14.6 s (30 / 30 MiB) and 1.5 s (23 / 23 MiB).
`pureSuite.rb` calls `target/release/evmrun call` with each production
hex file and compares both status and bytes with the recorded Solidity
revm outputs. It took 1.3 s (44 / 47 MiB). Gas is execution gas inside
that frame. The direct Solidity baselines and prior results are from e-6d.

| Runtime | Bytes | e-6d bytes | Gas | e-6d gas | Direct Solidity gas | Ratio to Solidity |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 22,415 | 23,638 | 1,933,290 | 2,285,394 | 1,057,449 | 1.828× |
| PG28 | 23,301 | 23,675 | 3,459,225 | 3,593,695 | 2,272,979 | 1.522× |

Gas decreased 15.41% and 3.74% respectively. EIP-170 headroom is
2,161 B and 1,275 B. Companion measurements used the e-6d binaries.

| Suite | Entry | Getter | Constructor | Unit | Total | Other fixture gas and bytes |
|---|---:|---:|---:|---:|---:|---|
| Fr255 v2 | 46 | 3 | 11 | 81 | 141/141 | F24 2,412,643 and F24s 2,699,060, both 23,582 B |
| Goldilocks3 | 60 | 57 | 13 | 161 | 291/291 | G26 3,879,343 and G26s 4,075,864, both 23,705 B |

The totals span configurations and include separate harnesses.
`ruby audit.rb` compares the proof numeral, site table and production
hex, then computes SHA-256 on raw bytes.

| Runtime | SHA-256 |
|---|---|
| F27 | `14099eebfbd5708d5033971f9e9bf42abbfdc7ca66628a27d7429b93d647d5d9` |
| PG28 | `ab9b8b3f5686eaef48c70fd8d4fee4610ec50add972ab9e5f5b04241aeaf0194` |

`bash link.sh` includes a separate `bash export.sh` with a byte comparison
of each graph. Line counts use `wc -l out/PG*.graph`. The source timings
below use the `source*` watch labels, excluding exports.

| Source | Graph lines | Outcome s | Process / group MiB | Export s |
|---|---:|---:|---:|---:|
| PG28 | 5,483 | 45.2 | 2,574 / 2,574 | 0.9 |
| PGverify | 5,428 | 37.0 | 2,374 / 2,374 | 1.0 |
| PGentry | 5,639 | 76.6 | 3,444 / 3,444 | 0.9 |

All three printed `[propext, Quot.sound]`. Generic entry missed the
60 s target. Rechecking with `bash lean.sh MatchPGentry` settings
and a 98,304 KiB stack took 75.5 s (3,396 MiB). An asynchronous
elaboration trial took 74.8 s (3,642 MiB).

### Proof modules and negative tests

From `$H`, `bash finalproof.sh` uses the existing checked turn modules,
runs the following generation command for each `k` in `F27 PG28`, checks
the resulting manifest in order, then checks `TamperEnd` and `SelectMut`.
`bash negative.sh` rechecks the individual negative test files.
`ruby audit.rb` traverses local imports, writes `F27.proofs` and
`PG28.proofs` and counts literal `decide +kernel` occurrences.
`bash replay.sh` provides a complete import-order rebuild from those
private sources. These commands require the local held-out files.

```sh
perl "$D/watch.pl" "split$k" "$L" -s 65536 --run "Split$k.lean" modules "Card$k" out/$k.{hex,facts,plan,low} 155000
bash lean.sh $(cat "Card$k.modules")
bash lean.sh TamperEnd SelectMut
bash negative.sh
ruby audit.rb
perl "$D/watch.pl" suiteReplay ruby pureSuite.rb
```

Each proof time sums the latest successful watched Lean invocation for
each file in its local import closure. These are cumulative measured
times including checks embedded in those files. They exclude proof
generation, failed attempts, Lake dependencies and previously imported
e-6d modules. The totals overlap by 19 shared modules, including both
code tables. PG28 includes `MatchPG`. F27 imports the earlier
`CfgF27`. The final file time is included in the total.

| Proof | Local modules | Lean s | Process / group MiB | `decide +kernel` | Final file s | Refused |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 83 | 639.1 | 2,944 / 2,944 | 3,773 | 1.4 | 700/700 |
| PG28 | 105 | 985.4 | 5,019 / 5,019 | 5,831 | 1.4 | 735/735 |

Generation of the final split modules took 1.3 s and 1.4 s
(1,453 and 1,501 MiB). The two `verified` files alone peaked at
1,451 and 1,449 MiB. The four-file final manifests contain the
invariant, closure of the loop, exit continuation and final theorem.
`suiteReplay` took 1.3 s (47 / 50 MiB) and reproduced both suites.

| Negative checks | F27 | PG28 |
|---|---:|---:|
| Graph refinement and rewrites | 63 | 76 |
| Code table, ABI gate, copy edge, descriptor or hash and precompile blocks | 358 | 259 |
| Local symbolic transitions and branch evidence | 244 | 229 |
| Restore, phase, carried bound, packed hash and staging | 22 | 165 |
| Final exits, saved prefix, capacities, copy and return | 11 | 4 |
| Changed scalar condition and reversed operands | 2 | 2 |

The first four rows took 24.5 s (1,333 MiB) and 27.4 s (1,340 MiB)
under `negative.sh`. The final two files took 0.8 s (1,506 MiB) and
0.9 s (1,486 MiB) across both targets. These are rejected local byte,
instruction-table and certificate mutations. Some are embedded in the
proof import closure. There is no claim of recompiling the entire
verifier for every mutation. A trial that increased the final step
budget by one still permitted the same halt. The negative test instead
cuts execution short before the halt.

### Regression gate

From the repository root, with the exports above, the full watched pass
used the default `HELDOUT` glob for arrays, draw, imt-do, rpow,
sphincs-plain-row1, sphincs-plain and stark128. As in e-6d, the last
directory lacks a check target. The local makefile supplies only that
target and runs `cd e6e && ruby pureSuite.rb`.

| Command after `perl "$D/watch.pl" LABEL` | Label | Seconds | Process / group MiB | Result |
|---|---|---:|---:|---|
| `make test` | endTest | 14.5 | 893 / 1,564 | 167 passed |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | endCheck | 592.5 | 3,050 / 9,541 | passed |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | endRerun | 829.6 | 2,207 / 3,525 | byte-identical against staged artifacts |
| `make heldout LEAN_NUM_THREADS=3` with `MAKEFILES="$H/Heldout.mk"` before `perl` | endHeld | 163.6 | 3,006 / 4,979 | passed |

The full pass preceded the last Lean proof and module assembly edits.
The Rust compiler and artifacts stayed fixed. After those edits,
`bash "$D/modulesCheck"` verified the two generated compact modules
in 1.9 and 2.3 s (peak 1,752 MiB), and `bash "$D/genBuf"` followed
by `cmp` against both files in `tests/array/formal/Arr` confirmed exact
regeneration. `perl "$D/watch.pl" arrayFinalCheck make -C tests/array check CHECK_JOBS=2 LEAN_NUM_THREADS=3`
passed in 69.3 s (1,738 / 1,805 MiB). It checked 158 negative
examples in `RelocationTamper.lean` and the compact differential
(`make -C tests/array compact`), 1,000/1,000 calls, 237 vs 424 B,
5,122 vs 4,848 mean gas, 1.057×. The compact runtime still loses on gas.

`git diff --numstat a8c0c1a HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
is empty. The proofs added no new trusted primitive.

## e-7c — Gas-weighted layouts and carried array lengths

**One watchdog stop.** The first PG28 front section repeated the same
continuation four times. The watchdog stopped `PGFront` after 223.0 s
at 7,721 MiB process and group (8,515 MiB combined). The replacement
checks the shared continuation once in `PGShared` and uses it in
`PGInitial`. No higher-cap retry. Across all runs, the maximum process and single-group readings
were both 7,721 MiB. The highest simultaneous total was 8,976 MiB.
Successful runs peaked at 5,189 MiB per process and 6,256 MiB per
group. These are sampled RSS from the watch logs. Some draft Rust
builds and Lean terms failed during development. The private split
drivers also use deliberate generator exits to capture partial terms.

### What the traces showed

I profiled the e-6e bytes first. The largest change came from recovering
the bounds on the nested tree loops. On F27, bodies 34, 38 and 60 fell
from 931,998 to 261,125 gas together. On PG28, the four corresponding
loops fell from 1,125,514 to 343,811. In each of these loops all six
accesses lost their guards and the trace stopped pushing two-byte memory
addresses immediately before loads and stores.

These are the ten hottest original bodies per verifier. Each row compares
the same computation. Removing one shared helper renumbered later PG28
bodies. PCs and counts refer to the compiled layout. A turn here counts a
visit to the start of the emitted range, so a changed layout can change
that count. Gas goes to the innermost range, with shared arithmetic
attributed to its caller. The access column counts static unguarded
loads and stores over all array accesses in the IR. `hot.rb` identifies
the masking multiply on a guarded address. The proof checks the
instructions and their evidence independently of this profiling heuristic.

| Entry | Body | PC range before → after | Visits | Gas | After hash 300 | Unchecked | PUSH2 memory |
|---|---:|---|---:|---:|---:|---:|---:|
| F27 | 38 | 10556-11037 → 8419-8551 | 304 → 298 | 329187 → 92304 | 329187 → 92304 | 0/6 → 6/6 | 16048 → 0 |
| F27 | 34 | 9360-9841 → 7706-7838 | 304 → 298 | 329187 → 92304 | 41140 → 10272 | 0/6 → 6/6 | 16048 → 0 |
| F27 | 60 | 16426-16907 → 13010-13142 | 253 → 247 | 273624 → 76517 | 273624 → 76517 | 0/6 → 6/6 | 13345 → 0 |
| F27 | 67 | 18153-18220 → 14442-14479 | 1071 | 181288 → 108460 | 181288 → 108460 | 0/1 → 1/1 | 6426 → 2142 |
| F27 | 57 | 15378-15674 → 12152-12344 | 119 | 84762 → 61319 | 84762 → 61319 | 0/6 → 1/6 | 4284 → 1904 |
| F27 | 54 | 14390-14612 → 11388-11505 | 136 | 63580 → 35632 | 63580 → 35632 | 1/3 → 2/3 | 3213 → 816 |
| F27 | 41 | 11483-11589 → 8920-9026 | 356 | 63401 | 63401 | 0/0 | 498 |
| F27 | 40 | 11353-11433 → 8846-8870 | 357 | 60979 → 22423 | 60979 → 22423 | 0/0 | 3570 → 0 |
| F27 | 31 | 8710-8839 → 7244-7315 | 204 | 58837 → 31909 | 0 | 0/2 → 2/2 | 2244 → 612 |
| F27 | 56 | 14769-14875 → 11600-11706 | 307 | 54320 | 54320 | 0/0 | 423 |
| PG28 | 104 → 103 | 20443-20494 → 17720-17832 | 1088 | 464865 → 373473 | 464865 → 373473 | 0/1 → 1/1 | 0 |
| PG28 | 63 → 62 | 11397-11821 → 10192-10324 | 297 → 289 | 294085 → 89901 | 294085 → 89901 | 0/6 → 6/6 | 11880 → 0 |
| PG28 | 55 → 54 | 9282-9706 → 8721-8853 | 297 → 289 | 294085 → 89901 | 30931 → 7772 | 0/6 → 6/6 | 11880 → 0 |
| PG28 | 59 → 58 | 10277-10701 → 9390-9522 | 297 → 289 | 294085 → 89901 | 294085 → 89901 | 0/6 → 6/6 | 11880 → 0 |
| PG28 | 85 → 84 | 17342-17766 → 14858-14990 | 246 → 238 | 243259 → 74108 | 243259 → 74108 | 0/6 → 6/6 | 9840 → 0 |
| PG28 | 97 → 96 | 19234-19486 → 16352-16685 | 119 | 210426 → 173655 | 210426 → 173655 | 0/5 → 2/5 | 1785 → 714 |
| PG28 | 19 → 18 | 2765-2834 → 2937-3007 | 192 | 134028 → 129612 | 0 | 0/4 → 4/4 | 192 |
| PG28 | 79 → 78 | 15066-15231 → 12917-12987 | 136 | 131937 → 100521 | 131937 → 100521 | 0/2 → 1/2 | 2176 → 272 |
| PG28 | 76 → 75 | 14163-14347 → 12276-12372 | 323 | 130135 → 70703 | 130135 → 70703 | 0/2 → 1/2 | 5168 → 646 |
| PG28 | 77 → 76 | 14426-14610 → 12449-12545 | 204 | 82297 → 44761 | 82297 → 44761 | 0/2 → 1/2 | 3264 → 408 |

| revm metric | F27 before → after | PG28 before → after |
|---|---:|---:|
| Gas after KECCAK256 number 300 | 1,369,559 → 707,400 | 2,703,810 → 1,754,700 |
| Stack shuffling gas | 726,581 → 311,500 | 1,432,254 → 754,210 |
| Push gas | 376,273 → 163,765 | 560,971 → 442,769 |
| PUSH2 gas | 294,069 → 86,457 | 304,149 → 96,546 |
| PUSH2 immediately before MLOAD or MSTORE, executions | 83,022 → 14,651 | 72,119 → 6,971 |
| CODECOPY gas | 6,681 → 6,680 | 16,830 → 16,830 |
| CALLDATACOPY gas | 707 → 707 | 1,679 → 1,679 |
| Shared FN entries | 0 → 0 | 4,823 → 3,381 |

The memory-address count includes fixed data and spills. Both PUSH1 and
PUSH2 cost three gas. Shrinking the immediate saves one byte. Avoiding the
spill saves execution gas. PG28's old `split` calls bucket was 116,064
**gas**. The new bucket is 81,456 gas. That distinction matters when
deciding which helpers merit inlining. Copy opcodes were a much smaller
target. This stage retains the existing compaction and clearing algorithm.
It does not implement loop-carried byte-offset strength reduction or
region coloring. PG28 body 103 still uses 373,473 gas, including 153,408
in helpers. Body 96 still has three guarded accesses out of five.

### Compiler and proof changes

- `--hot 1` enables a different layout objective. Default builds keep
  the conservative comparison. Among structured candidates, a deployable
  layout ranks first. The estimate prices 200 gas per linked byte plus
  `--runs` times execution gas (default 500). Starting from one turn,
  each loop contributes its extra turns weighted by the trip count of
  its enclosing loops. `--turns` defaults to eight in this mode. Prices
  saturate and the structured output rejects code above 24,576 B.
  Individual cold paths can get dearer. These prices guide search only.
- The search raises the minimum nested beam to three and spends more
  work on shared helpers of up to 96 operations (beam at least 16, five
  moves and six swaps). Pressure scheduling and rematerialization compete
  even when one adds bytes. F27 chose 18,618 B over an 18,528 B pressure
  candidate. PG28 chose 20,908 B over a 20,309 B pressure candidate.
- The bound search carries more word/length relations, substitutes known
  terms and searches for combinations with slack. Shared scalar calls
  preserve applicable array facts. Lean proves that a word length fits
  and accepts the reverse inequality only with evidence that the actual
  length fits. The large Rust search sentinel is serialized as the true
  word modulus. Lean rechecks the linear combination at full precision.
  `FactsTest` exercises missing and invalid evidence. The loop rule
  carries a separate state predicate alongside `BoundsHold`. The proof
  generator retains parked words and constants through turns.
- PG28 uses the same computation with the sharing annotation removed
  from one scalar helper (`mulBase`) in a private source copy. This is
  an explicit inlining choice. The compiler has no verifier-specific
  recognizer. The other shared helpers retain their jump frames.
  The new source link is checked with scalar frames enabled.

### Execution measurements

| Configuration | Prior gas | New gas | Prior bytes | New bytes | Direct solc | Bar |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 1,933,290 | 982,953 | 22,415 | 18,618 | 1,057,449 | 1,076,939 |
| PG28 | 3,459,225 | 2,287,693 | 23,301 | 20,908 | 2,272,979 | 2,289,962 |
| F24 | 2,412,643 | 1,038,092 | 23,582 | 18,611 | — | — |
| F24s | 2,699,060 | 1,230,284 | 23,582 | 18,611 | — | — |
| PG26 | 3,879,343 | 2,465,782 | 23,705 | 20,929 | — | — |
| PG26s | 4,075,864 | 2,538,705 | 23,705 | 20,929 | — | — |

The named entries are below their bars by 93,986 and 2,269 gas.
F27 beats direct solc by 74,496. PG28 loses by 14,714. Both miss the
stretch goals of 950,000 and 1,900,000. Prior figures and direct solc
are from e-6e. The companion rows use the e-6e fixture harness baselines.

| Optimized `evmrun split` | Compute | Needed copies | Other copies | Branches and loops | Calls |
|---|---:|---:|---:|---:|---:|
| F27 | 356,042 | 259,565 | 174,693 | 192,437 | 216 |
| PG28 | 832,125 | 697,306 | 426,002 | 250,804 | 81,456 |

| Optimized `stretches` | Through hash 10 | 11–100 | 101–200 | 201–300 | Rest |
|---|---:|---:|---:|---:|---:|
| F27 | 85,130 | 122,718 | 33,821 | 33,884 | 707,400 |
| PG28 | 381,200 | 83,847 | 33,740 | 34,206 | 1,754,700 |

The replay matched exact status and bytes for 141/141 Fr255 cases
(46 entry, 3 getter, 11 constructor, 81 unit) and 291/291 Goldilocks3
cases (60 entry, 57 getter, 13 constructor, 161 unit). The suites use
the configured entries and separate companion harnesses. Neither single
runtime processes the entire suite by itself.

### Search and sharing experiments

These single-call measurements use the e-6e graphs for the first
three rows. All use `--hot 1 --turn-jumps 1 --shapes 0 --again 0
--moves 3`. Each entry gives gas, runtime bytes and watched compile
seconds. The small budget uses F27/PG28 places 9/10. The others use
16. Swaps are 2/6 except at beam 10, where both use 10.

| Layout | F27 gas / B / s | PG28 gas / B / s |
|---|---:|---:|
| Beam 1 (`bash budget.sh`) | 1,299,463 / 20,893 / 3.5 | 2,693,066 / 21,684 / 8.8 |
| Beam 4 (`bash budget.sh`) | 982,953 / 18,618 / 3.8 | 2,314,236 / 19,576 / 9.6 |
| Beam 10 (`bash wide.sh`) | 982,433 / 18,612 / 21.3 | 2,293,436 / 19,585 / 25.0 |
| Selected beam 4 with PG28 selective inlining (`bash next.sh`) | 982,953 / 18,618 / 3.9 | 2,287,693 / 20,908 / 10.1 |

The extra search at beam 10 saved 520 gas on F27 at over five times
the compile time. It still left PG28 above the limit. At beam 4 the
one PG28 annotation change saved 26,543 gas at a cost of 1,332 bytes.
The selected row has the full proofs. These experiments measure
combinations of search parameters. They do not isolate a beam effect.

### Proof and tamper audit

The checked statements are
`∀ cd, Runs cd CardF27.runtime (Outcome.of (runF27 cd))` and
`∀ cd, Runs cd CardPG28.runtime (Outcome.of (runG28 cd))`.
Both `verified` and the corresponding kernel `runs` print only
`[propext, Quot.sound]`. The checked composition includes the source
link, graph rewrites, ordered failures, first and recurring turns,
heap relocation and the exact runtime literal. As in e-6e the private
proofs compose generated modules with specialized continuation proofs.
Stock `GenArr` alone does not emit these entire proofs. In PG28 the
inner allocation changes the heap layout. The turn proof uses
`BoundsHold.relayout` on entry to that scope and again on exit.

| Import closure | Modules | `decide +kernel` | Cumulative s | Peak process / group MiB | With extra tests, modules / s | Negative checks refused |
|---|---:|---:|---:|---:|---:|---:|
| CardF27 | 77 | 3,961 | 741.4 | 3,097 / 3,097 | 82 / 746.7 | 670/670 |
| CardPG28 | 161 | 5,766 | 1,093.9 | 5,189 / 5,189 | 171 / 1,121.8 | 787/787 |

`ruby audit.rb` walks local imports, counts literal tactic invocations
and negative examples, and sums the latest successful watch time per
module. These totals exclude imported libraries, cached external source
dependencies, extraction, failed drafts and retries. They include 464
and 235 negative examples in the respective closures. Including the
separate tests gives 4,167 and 6,318 kernel decisions. Negative checks
exercise trace decoding, pointer selection, copies, guards, bounds,
relocation, loop exits, scalar rewrites and F27 precompile calls.
They count checked examples, without claiming distinct mutations or
exhaustive coverage. The final Card modules alone took 1.2 and 1.3 s
at 1,434 and 1,480 MiB process and group, respectively.

The audit compares each literal with both its Sites module and the
measured hex. SHA-256 of the decoded runtime bytes follows.

| Entry | SHA-256 |
|---|---|
| F27 | `97933e7d942c3af5b3b0e6554a9b7eee22e1f539390d970281f0f33867317dfe` |
| PG28 | `3efbd17d04d9730533dc3d0fb197fa2b56581666acb461f85ca35877773cd813` |

The proofs quantify over calls in the Lean model. They do not establish
gas sufficiency, deployment, the cost model, revm behavior, mathematical
correctness of the hash or precompile oracles, protocol security, or
equivalence to Solidity on untested inputs. No new full proof is claimed
for the companion configurations, getters, constructors or unit harnesses.

### Other workloads

Mean execution gas on matching inputs below compares the prior
artifacts with the hot candidates. `more.sh` uses the selected search
budget with six swaps. `comp.sh` uses beam 3 and nine places for the
two standalone Goldilocks3 components after the first layout attempts
failed. The six known SPHINCS cases differ from the bar workload.

| Workload | Matching inputs | Mean gas before → after | B before → after |
|---|---:|---:|---:|
| filter-pair | 1,064 | 24,627 → 19,125 | 761 → 505 |
| odd-totals | 1,000 | 2,987 → 3,037 | 331 → 277 |
| layer | 5,001 | 1,052 → 1,068 | 158 → 130 |
| externalLinearK | 3,002 | 20,086 → 19,249 | 2,286 → 2,167 |
| Plain SPHINCS | 6 | 88,520 → 89,804 | 5,459 → 5,562 |
| Goldilocks3 constraintsK | 153 | 189,922 → 178,116 | 18,789 → 17,895 |
| Goldilocks3 oodsK | no deployable candidate | — | 30,092 → 30,888 rejected |

Only the improved in-repo filter-pair was regenerated and re-proved.
Its tamper file contains 128 negative examples. The held-out component
trials are differential measurements only. With no deployable layout
among its candidates, standalone oodsK failed the hot mode size check.
Its smallest observed pressure candidate was 28,741 B.

### Commands and final gates

Run from the repository root. Drivers, manifests, fixtures and verifier
proofs remain private in the held-out workspace. The watcher records
elapsed seconds and process, group and simultaneous RSS in
`$D/runs.txt`. The compiler and Lean scripts use the same limits.

```sh
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
export R=$PWD D=/tmp/adder-dx/e7c S="$PWD/.context/heldout/stark128"
export H="$S/e7c" E="$S/e6e" O="$S/e6d" W="$D/watch.pl"
export A="$R/target/release/adder" V="$R/target/release/evmrun"
cd "$E/out"
for k in F27 PG28; do
  perl "$W" "$k.profile" bash -c '
    n=$1
    "$V" split "$n.hex" 0 1 "in:$n.txt"
    "$V" prof "$n.hex" "cd:$(cat "$n.txt")"
    "$V" stretches "$n.hex" "$(cat "$n.txt")" KECCAK256 10 100 200 300
    "$V" trace "$n.hex" "$(cat "$n.txt")" > "$H/$n.trace"
  ' -- "$k"
done
cd "$H"
bash inline.sh
bash next.sh
bash measure.sh
bash budget.sh
bash wide.sh
for k in F27 PG28; do
  ruby hot.rb "$k" "$E/out" "$k.trace" > "$D/$k.before"
  ruby hot.rb "$k" out "out/$k.trace" > "$D/$k.after"
done
perl "$W" suite ruby pureSuite.rb
perl "$W" more bash more.sh
perl "$W" comp bash comp.sh
ruby audit.rb
for k in F27 PG28; do
  bash lean.sh $(cat "$k.proofs" "$k.tests")
done
cd "$R"
perl "$W" filter bash "$D/filter.sh"
grep -c '^example' tests/array/formal/FilterPairTamper.lean
bash "$D/gate.sh"
git diff eaa0a78 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean
```

`inline.sh` checks the PG28 source and runs
`bash trial.sh selective --hot 1 --places 16 --turn-jumps 1 --beam 4`.
`next.sh` recompiles and compares hex, facts, plan and low against the
selected files in `out/`. The exact effective compiler invocation is
`"$A" lean "out/$k.graph" finalBuild "$k" --shapes 0 --beam 4 --again 0
--moves 3 --swap "$swap" --places 16 --turn-jumps 1 --hot 1`.
The F27 and PG28 rebuilds peaked at 30/30 and 49/49 MiB process/group.
`measure.sh` builds the four companions and repeats the profile commands
on the selected files. The fixture comparison took 1.2 s at 45/48 MiB.
The private proof extraction used `bash edges.sh`,
`bash route.sh Post2 Next2` and `bash pgroute.sh PGStart PGMore`.
The manifest commands above replay the resulting Lean files in
dependency order. No generator exit counts as proof acceptance.

| Watched command in gate.sh | Result | Seconds | Peak process / group MiB |
|---|---|---:|---:|
| `make test` | 169 passed | 14.7 | 899 / 1,535 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | passed | 246.8 | 2,879 / 6,256 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical | 840.4 | 2,205 / 3,893 |
| `MAKEFILES="$H/Heldout.mk" make heldout LEAN_NUM_THREADS=3` | passed | 47.7 | 2,027 / 5,206 |

The held-out makefile adds a fixture check in the stark128 parent.
The diff against eaa0a78 is empty in Lang, Plain, Evm and Check.

## The first design, as it was written

What follows is the plan of the first pass, unchanged but for this
line. Its measurements stand (the walls' gas, the wide state, the
reader statement by statement); its structures are the ones held to
the measure above, and its estimate of the proof file is replaced by
the profile above.

## One `verify`, from the proof to the return

`verify(uint32 initA, uint32 initB, uint32 outRow0, bytes proof)`
returns nothing: it passes or it reverts with one of about 20 errors. The
configuration (the log of the size, the blow-up, the last layer's
degree, the queries, the fold step, the bits of work, the root of the
preprocessed tree, the channel's first digest) is immutable in the
Solidity, set by the constructor. Here it is a Lean structure the
function takes, and the kernel is read at one value of it: one artifact
for a configuration, as one deployment is. What the constructor checks
of a configuration (`InvalidPcsConfig`, `InsufficientQuerySecurity`) is
a `decide` about that value in the `Statements.lean`, not code.

Nothing of the proof is copied: a sampled value, a row, a witness and
the last layer's coefficients are calldata, read again where used at an
offset from a cursor. What is kept is what is computed. Capacities are
for 31 queries; an array's capacity is the power of two at or above its
bound.

```
K0  verify, the kernel: a straight line of requirements, calls and loops
 |  words it holds: base (where the proof starts), cursor, digest, nDraws,
 |  the three public inputs, r, oodsX, oodsY (4 residues each), err
 |
 1  header: 6 bytes against the configuration, nonce, nTrees = 3, three
 |  roots, root0 against the pinned one            -> requirements of K0
 2  transcript: mixRoot, mixU64, mixU32s, mixRoot, draw r, mixRoot, draw t
 |    mix*   a hash of bytes of words, fixed cuts  -> nodes of K0
 |    draw   F  drawFelt(digest, nDraws)           -> a function holding
 |              a loop that ends when a draw is accepted (L, until)
 |    point  F  qinv, qmul: oodsX, oodsY from t    -> functions
 3  17 sampled values: count = 17, each canonical  -> 18 requirements
 4  constraints: vanish by 7 doublings (L, 7 turns, state 4 residues),
 |    the fold of 6 squares (L, 6 turns, or written out), one comparison
 |    QM31 arithmetic as functions on residues     -> 2 requirements
 5  commitments: mix the 17 values (a hash of 304 bytes of calldata
 |    words), draw; first root, draw; one inner root, draw (the
 |    configuration fixes how many); the last layer's length n in
 |    {1,2,4,8,16}: canonical (L, n turns, err), and its hash chosen
 |    among the five lengths (a choice of K0)
 6  work: one hash, the top bits zero               -> a requirement
 7  queries
 |    raw[32]   L 31 turns: a word drawn each 8th turn (hash in the turn),
 |              raw[i] := a limb under the mask            puts raw
 |    sort      L 30 turns, each calls F insert(raw, i): L until
 |              raw[j-1] <= key, at most i turns           puts raw
 |    unique    L 31 turns: pos[u] := raw[i] where it is new, u += new
 |              -> pos[32], nU
 8  three trees, F merkle(root, height, nCols, pos, nU, cursor):
 |    leaves    L nU turns: hash[i] := keccak of the row at the cursor
 |    layers    L height turns, each calls F layer(pos, hash, len, wit):
 |              L until i >= len, a turn takes a pair or a witness
 |              (a choice of values), writes pos[out], hash[out]
 |    -> the root's requirement, three of err, the cursor after
 9  quotients, F answers(...):
 |    c[17]     L 17 turns over the sampled values (calldata), powers of
 |              the coefficient                              puts c
 |    points    L nU turns: F point(index): L 8 turns or fewer over the
 |              table (T), denominators                      puts den, py
 |    inverse   F batchInv(den, nU): L forward, one inverse, L backward
 |    rows      L nU turns, each: 17 products with c (L over a tree's
 |              columns in a function), canonical -> err     puts ans
 10 FRI, first layer and one inner layer, F friLayer(...):
 |    rebuild   L over the queries: subsets counted; L over subsets,
 |              each 4 values from an answer or a witness (a choice of
 |              values)                    puts flat[128], init[32], q[32]
 |    merkle    leaves of 64 bytes, then the layers as in 8
 |    fold      twiddles[128] by F point, F batchInv, L over subsets:
 |              three foldPair                               puts ev[32]
 |    last layer: L over the queries, each F evalLine(coefficients in
 |              calldata, x): doublings[8], basis[64] built by two loops,
 |              a dot product; compared -> err
 11 the cursor at the proof's end                   -> a requirement
    return nothing
```

Against the Solidity, a function for a function:

| Solidity | Here | Kind |
|---|---|---|
| `WideFibVerifier.verify` | K0 | kernel |
| `KeccakChannel.mixRoot`, `mixU64`, `mixU32s`, `mixFeltsCalldata`, `verifyPowNonce`, `drawU32sWord` | a `hash` node each, in K0 or in a turn | nodes |
| `drawTwoSecureFelts`, `drawSecureFelt` | `drawFelt` | function, a loop until |
| `QM31.*`, `CM31.*`, `M31.inv` | `qmul`, `qinv`, ... on residues | functions or written out |
| `canonicCosetVanishing`, `repeatedDoubleXQM31` | a loop of 7 turns | loop |
| `_commitAndOpenTrees` | steps 5 to 8 of K0 | K0 |
| `_sampleQueryPositions` | three loops, `insert` | loops, a function, arrays |
| `_preparePreprocessedQueries` | nothing: the trees have one height in this verifier and it is the identity (said in the `Statements.lean`; Tornado needs it) | |
| `verifyTraceFromCalldata`, `verifyFriLayer` | `merkle`: the leaves' loop | function, a loop, arrays |
| `_verifyInPlacePtr` | the layers' loop and `layer` | loop, a function, a loop until, arrays |
| `initGenTable`, `indexToPointFast` | `point`: a table and a loop | function, `pick` |
| `_computeSinglePointFriAnswers` | `answers` | function, loops, arrays |
| `M31.batchInvInPlace`, `CM31.batchInvInPlace` | `batchInv` | function, two loops, arrays |
| `verifyDecommit`, `_verifyLayerCommitAndRebuild`, `_rebuildEvals` | `friLayer`, `rebuild` | functions, loops, arrays |
| `foldFirstLayerStep2`, `foldLineCosetsStep2` | `fold` (the step is the configuration's, so one of them is read) | function, a loop, arrays |
| `packLinePolySwar`, `evalLinePolySwar` | `evalLine` on residues, no packing | function, loops, arrays |

What passes between the steps:

| Value | Made by | Read by | Form |
|---|---|---|---|
| the channel: `digest`, `nDraws` | 2 | 5, 6, 7 | two words: arguments and results, a loop's state in 7 |
| `cursor` | each step that reads the proof | the next | a word |
| `err` | any loop or function that can fail | a requirement of K0 after it | a word: 0, or the first error's number |
| `r`, the point, the coefficients drawn | 2, 5 | 4, 9, 10 | 4 residues each |
| `pos[32]`, `nU` | 7 | 8, 9, 10 | an array and a count |
| `hash[32]` | the leaves' loop | the layers' loop | an array inside `merkle` |
| where each tree's rows start | 8 | 9 | 3 words |
| `c[32]` (17 used), `den[32]`, `py[32]` | 9 | 9 | arrays inside `answers` |
| `ans[32]` | 9 | 10 | an array of 4 residues an entry: 128 words |
| `flat[128]`, `init[32]`, `q[32]`, `nS` | `rebuild` | the layer's Merkle and its fold | arrays and a count, 4 residues an entry in `flat` |
| `ev[32]`, the queries of the next layer | `fold` | the next layer, the last | arrays, a count |

Whether the code fits 24,576 B is an estimate and a weak one. The
baseline is 19,534 B. Where the README has both sizes for the same
function, ours is 0.6 to 1.45 of the baseline's (T3 13,199 B for
23,478 B, MiMC 11,082 B for 11,698 B, `hashUpTo5` 6,533 B for 4,514 B),
larger where a body is written out. Written as above, in loops and
functions, that range is 12 to 28 kB: it may not fit. Two things pull
the other way: QM31 arithmetic on four residues is more instructions
than the baseline's packed words, and each array read or write is five
instructions.

If it does not fit, the cut is where the baseline's own is for the
other verifiers, by a contract of its own for a part that takes words
and returns words:

- The language has no call to another contract, and it gets none for
  this. A part is a kernel of its own with its own theorem; what joins
  two is a Solidity contract of a few lines that calls the first, hands
  its return to the second and reverts as they do. The joint is not
  proved: it is read, as an `Asks` contract is.
- The cut that carries least: after step 9. The first contract returns
  `pos`, `nU`, `ans`, the channel's coefficients for FRI and the cursor
  (about 170 words); the second takes them with the proof and does step
  10 and 11. FRI is 47% to 63% of the gas and, by the baseline's
  functions, about a third of the code.
- For Tornado and TinyVm the evaluator is a third contract, as it is
  in the baseline.

A cut costs the copy of the words handed over, about 3 gas a word and
the memory, and one call: some 3,000 gas in 1.4 million.

## The walls

For each: what the verifier needs, the design, the function that uses
it sketched as it would be written, what changes in `Lang.lean`,
`Plain.lean`, `Evm.lean`, `Check.lean` and `Refine.lean`, the rule and
the stem of its soundness, and a second user. `Lang.lean`, `Plain.lean`
and `Evm.lean` are what a person reads: a change to one of them is a
change to what is trusted and is marked **trusted**. The verifier is
an ordinary function, so of the three it is `Plain.lean` its theorem
rests on; `Lang.lean` is what a kernel written with `Build` rests on,
and it changes too wherever the kernel language does.

No design here changes `Evm.lean`: every instruction used (MLOAD and
MSTORE at any offset, KECCAK256, CALLDATACOPY) is modelled already.

### An array as long as the proof says

`memory.md`'s third shape, with three things more. The third shape is
an array of `len` components in one loop's state, read by a node `wat`
and written by `puts` beside `next`. The verifier's arrays differ in
three ways:

1. **The length is the proof's.** A capacity with a count beside it
   does it, and needs nothing new: the count is a word of the state,
   and a loop's count is a node already. `pos[32]` with `nU` is an
   array of 32 and a word.
2. **An index is not bounded by anything the checker sees.** In the
   third shape a read past `len` is 0 and a write past it is nothing,
   and the checker asks for the index's bound to be below `len`. Here
   the indices that matter are held in range by what the loop keeps
   true (`u <= i` when duplicates are dropped, `out <= i` when a layer
   is compacted), which no bound of a tag says. So the index is taken
   modulo the capacity, a power of two: `wat base k x` is parameter
   `base + (x mod 2^k)`, and a write goes to the same place. The code
   is an AND with a mask before the shift, 6 gas with its PUSH, and the
   rule is `cslot`'s shape (AND, SHL, ADD, MLOAD), which the checker
   has for a table. Where the checker does know the index's bound (a
   turn's counter under a count it knows) the AND is left out.
   The other choice, 0 and nothing past `len`, needs either a proof of
   the bound the optimizer cannot give or a comparison at each access
   (16 gas at a read to keep the address in range, 6 at a write): the
   Merkle layer makes six accesses a turn. In both readings the
   function is the Solidity's on every input, since no index leaves
   its range; they differ in what the code must do for a case that
   does not occur.
3. **An array passes from a loop to the next and through a call.** In
   the language this is nothing new: a state is a list of words, a
   function's arguments are a list of words, and an array of 32 is 32
   of them (`wat` reads the environment, a loop's or a call's). What
   is new is where they lie. An array is a stretch of memory at a
   fixed place for the whole call of the kernel; a loop's first state
   names it by the stretch's 32 nodes, a call's arguments the same,
   and the optimizer passes nothing where caller and callee agree on
   the place. A function that takes an array is laid out once for the
   place it is given (a parameter of its code, as `.base` is for
   results at an address) or, where every call gives the same place,
   at that place.

A conditional write is a write of what is there: `put a i (choose c v
(at a i))`. It needs no rule; the optimizer may skip the store on a
branch later, and that is gas.

Written, with `at` and `put` for the two operations:

```lean
-- _sampleQueryPositions: the sort. One element put in its place.
@[plain_fn] def insert (raw : Arr 5) (i : Nat) : Arr 5 :=
  let key := at raw i
  let (j, raw) := iterateWhile i (i, raw)
    (fun _ (j, raw) => wand (wlt 0 j) (wlt key (at raw (j - 1))))
    (fun _ (j, raw) => (j - 1, put raw j (at raw (j - 1))))
  put raw j key

-- and the duplicates dropped: pos[u] := raw[i] where it is new.
def unique (raw : Arr 5) : Arr 5 × Nat :=
  iterate 31 (zeros 5, 0) fun left (pos, u) =>
    let i := 31 - left
    let x := at raw i
    let new := wor (wiszero i) (wiszero (weq x (at raw (i - 1))))
    (put pos u (choose new x (at pos u)), u + new)

-- _verifyInPlacePtr: one layer. A pair, or a node and a witness.
@[plain_fn] def layer (cd : Call) (pos hash : Arr 5) (len wit witEnd : Nat) :=
  iterateWhile len (0, 0, pos, hash, wit, 0)
    (fun _ (i, _, _, _, _, err) => wand (wlt i len) (wiszero err))
    (fun _ (i, out, pos, hash, wit, err) =>
      let p := at pos i
      let paired := wand (wlt (i + 1) len) (weq (wxor p 1) (at pos (i + 1)))
      let other := choose paired (at hash (i + 1)) (root26 (cd wit))
      let short := wand (wiszero paired) (wiszero (wlt wit witEnd))
      let bit := wand p 1
      let h := keccakOf [(choose bit other (at hash i), 0, 26),
                         (choose bit (at hash i) other, 0, 26)]
      (i + 1 + paired, out + 1, put pos out (wshr 1 p), put hash out h,
       wit + 26 * (1 - paired), choose short merkleWitnessTooShort err))

-- batchInvInPlace: the products forward, one inverse, backward.
@[plain_fn] def batchInv (v : Arr 7) (n : Nat) : Arr 7 × Nat :=
  let (pre, acc) := iterate n (zeros 7, 1) fun left (pre, acc) =>
    let i := n - left
    (put pre i acc, mul acc (at v i))
  let (v, _) := iterate n (v, inv acc) fun left (v, a) =>
    (put v (left - 1) (mul a (at pre (left - 1))), mul a (at v (left - 1)))
  (v, wiszero acc)        -- the second word is M31ZeroInverse
```

- `_rebuildEvals` is the same pieces: a loop over the queries that
  counts subsets (a word of the state for the last subset seen), then
  a loop over subsets whose four entries are each `choose match (at ans
  qi) (witness at the cursor)`, with `qi` and the cursor moved by the
  bit, written to `flat` at `4 * s + off`, a turn's counter. Its two
  `break`s are `err`.
- `computeMultiPointFriAnswers` (Tornado) adds a search that returns
  early (`_findOrAddBatch`, a loop until), appends where the data says
  (a conditional write at a count) and three loops inside one another
  (a loop in a function in a loop's function, which the language
  allows). Its batches are built from the sample specs alone, and the
  specs are the evaluator's constants but for one field: whether the
  reader can work the batches out while it reads, so that only the
  loops over queries remain, is to be looked at when Tornado is
  reached, not before.

Changes:

- `Lang.lean`, **trusted**: the constructor `wat`, its line of
  `evalNode`, `puts` in `Body`, the function that applies them and
  `turn` through it. About 25 lines, as `memory.md` counts, and every
  theorem about a loop is restated through `turn`.
- `Plain.lean`, **trusted**: `at` and `put` on a list (`getD` and
  `set` at the index modulo 2^k), `zeros`: about 8 lines. This is what
  the verifier's theorem reads.
- `Check.lean`: a second kind of place, a stretch (`Place.arr off k
  base`: from `off` on lie 2^k words, word i the parameter `base + i`),
  and the pending writes of the turn. Rules `cat` (a read: the offset
  is exactly the stretch's start and a node under the mask shifted by
  5; leaves the `wat` node, or the value of a pending write to the
  same index node), `cput` (a write, remembered in order), `arrStep`
  (the back edge: the writes remembered are the body's `puts`, in
  order; then the stretch is the next state's), `arrEnter` and
  `arrLeave` (a loop's first state and its result; a call's arguments
  and results the same way). `memory.md` counts 80 to 120 lines of
  check and 400 to 700 of proof for the third shape in one loop; the
  stretch through a call is the region rule that is there
  (`writesIn`, `Kept`, `BackIn`: 124 lines of `Call.lean`) said of a
  stretch, counted here as 150 to 300 more.
- `Refine.lean`: a body's facts with writes, and a read after a write
  in the same turn (the reader gives `choose (weq i j) v (wat ..)`
  where it cannot tell the indices apart). Not counted by `memory.md`;
  150 to 250 lines by the size of the loop's part there (72 lines) and
  of `turn_rel`.
- The stem of soundness: `MemOk` gains, for each stretch, "word i at
  `off + 32 i` is the value of parameter `base + i` after the writes
  remembered". `cat` reads it (the mask gives `i < 2^k`, so the
  address is inside the stretch and no other write's place); `cput`
  extends the writes; at the back edge the writes are the body's
  `puts` and `turn`'s definition gives the next state. It is
  `memOk_retag` in the other direction: the same induction on turns.
- Second user: `processMultiProof` (I of the candidates in
  `testing.md`, with a capacity for its length) and the NTT (J). Two
  kernels under `tests/`: an insertion sort and an array handed to a
  function.

### A branch in a loop's body, and a revert there

Read through the functions on WideFib's path, no loop needs a branch
that does different work. Each is one of three things:

- **A choice of values**: a pair or a witness in a Merkle layer, an
  answer or a witness in `_rebuildEvals`, a value new or not. `choose`
  in a loop's body is refused today, but for the one shape `cstore`
  takes. The design is not a branch: `choose c x y` on a bit, laid out
  with no jump as `y xor ((x xor y) and (0 - c))`, 12 gas after its
  operands. The kernel of words holds the four operations; one fact
  says they are the source's `ite` node.
- **A configuration's choice**: the fold step, the number of columns
  of a tree, how many inner layers. The reader works these out, since
  the configuration is a constant.
- **Work skipped**: `if nib` in `indexToPointFast` (a window whose
  digit is 0). Taken as a product with the table's entry for 0, the
  point (1, 0); what it costs is below, at the table.

A revert in a loop is an error's number kept in the state, as the
Solidity itself does in its two hottest loops (`errCode` and `break`
in `_verifyInPlacePtr` and `_rebuildEvals`), and a requirement of K0
after the loop or the function: `require (err = 0)`, one for each
error that step can raise, with that error's bytes. `control-flow.md`'s
first shape, a body that requires, is not needed and stays unbuilt.
The loop stops at the error by its own condition where it is a loop
until, and runs on to no effect where its count is fixed (the 17
sampled values, the last layer's coefficients, the queries' rows).

- `Lang.lean`, `Plain.lean`, `Evm.lean`: nothing.
- `Check.lean`: nothing, if the four operations are ordinary nodes of
  the kernel of words.
- `Refine.lean`: one way for a fact, `selOk`: the node is `xor y (and
  (xor x y) (sub 0 c))`, `c` is a bit by `isBit`, and it stands for
  `ite c x y`. Its soundness is `isBit_sound` and two cases of
  arithmetic on words. 40 to 80 lines with the generator's part.
- A requirement of K0 on a function's result needs nothing new: a
  result is a node. That a function called by a turn may itself branch
  (`twoPicks` has a function that branches; a turn may call) is
  assumed available and not tested here; nothing on WideFib's path
  depends on it.
- Second user of `selOk`: A of the held-out four (`_verify` of the
  incremental tree), whose three choices in the loop's body were
  written again as arithmetic by hand; `examples/merkle` where its
  choice is not the hash's pair.

What this gives up, said once: after an error the function goes on
computing to the next requirement, where the Solidity stops. The
return and the revert data are the same; the gas of a failing call is
not.

### A loop that ends on a condition

Of `control-flow.md`'s two shapes it is the second, the remaining
turns skipped, in its trusted form: `stop` in `Body`, tested by `turns`
before each turn, and `iterateWhile` in `Plain.lean`. The first shape
is the revert in a loop, replaced above. The loops:

| Loop | Count | Stops when |
|---|---|---|
| `drawTwoSecureFelts` | 2^32 (`nDraws` is 32 bits) | a draw has its eight limbs below 2^32 - 2 |
| the sort's `insert` | `i` | the element before is not larger |
| a Merkle layer | `len` | the index has passed `len`, or an error |
| `_rebuildEvals`, a subset's entries | 4 | an error (or written out) |
| `_findOrAddBatch` (Tornado) | the batches | the point is found |

`indexToPointFast` is not among them: its loop ends when the index's
remaining bits are 0, and how many windows an index of a given domain
has is the configuration's, so its count is a number.

The form with no trusted change, a word that says done and every
component an `ite` on it, runs every turn: a Merkle layer would run
`len` turns for the `len/2` to `len` it needs, and a turn that does
nothing still computes a hash unless it branches. The trusted form is
taken for that reason.

`drawFelt` and the theorem: the Solidity's loop has no bound and ends,
if ever, when the gas does. With the count 2^32 the two agree on every
call that any gas can pay for (a try is rejected with probability
2^-28, and 2^32 tries are past any block), and the `Statements.lean`
says that the function is not the Solidity's beyond it.

```lean
@[plain_fn] def drawFelt (digest nDraws : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let (h, n, _) := iterateWhile (2 ^ 32) (0, nDraws, 0)
    (fun _ (_, _, ok) => wiszero ok)
    (fun _ (_, n, _) =>
      let h := keccakOf [(digest, 0, 32), (n, 28, 4), (0, 31, 1)]
      (h, n + 1, accepted h))
  (limb h 0 % p, limb h 1 % p, limb h 2 % p, limb h 3 % p, n)
```

- `Lang.lean`, **trusted**: `stop : Option Nat` in `Body`, and `turns`
  testing it: about 8 lines, inside what every loop means.
- `Plain.lean`, **trusted**: `iterateWhile`, 5 lines.
- `Check.lean`: no rule. The head forks twice, on the counter
  (`forkOk`) and on the stop node (`forkValOk`).
- `Loop.lean`: the case of `loop_sound` and of `loop_to`, 40 to 70
  lines; `Refine.lean` 60 to 100. `control-flow.md` counts 270 to 450
  in all, 550 to 900 doubled.
- The stem: `turns` with a stop is `turns` of the turns taken; the
  induction of `loop_sound` gains the case where the stop node is
  nonzero at the head, which is the exit with the state as it is.
- Second user: the loops `control-flow.md` lists for this shape; an
  insertion sort under `tests/` is the first.

### A table read at a number computed

`indexToPointFast` multiplies eight entries of a table of 128 points,
one for each four bits of the index. `Lang.lean` has the node: `pick
table mask j` is the table's entry at the bits of parameter `j` under
the mask, and `j` is any parameter. Only the reader and the checker
tie it to the turns left. So the entry is read in a function whose
argument is the number, and nothing trusted changes:

```lean
def genX : List Nat := [...]      -- 128 residues, from GEN_WIN4
def genY : List Nat := [...]

@[plain_fn] def entry (n : Nat) : Nat × Nat :=
  (Mod.entry p genX n, Mod.entry p genY n)

/-- The point of an index: the product of its windows' entries. -/
def point (windows : Nat) (index : Nat) : Nat × Nat :=
  let (_, x, y) := iterate windows (index, 1, 0) fun _ (idx, x, y) =>
    let (ex, ey) := entry (16 * (7 - (windows - left)) + wshr 28 idx)
    (wand (wshl 4 idx) 0xffffffff, sub (mul x ex) (mul y ey),
     add (mul x ey) (mul y ex))
  (x, y)
```

- `Lang.lean`, `Plain.lean` (`Mod.entry` is there), `Evm.lean`:
  nothing.
- `Check.lean`: `cslot` reads a table by the loop's counter (`Tag.slot
  k mask scale base`); it is to take a parameter of a function the
  same way. About 15 lines of check and 60 of proof, by `cstore`'s
  size. The table is in memory before the first call, as a loop's is
  before the loop, and kept past calls as `hashRounds` keeps one.
- The reader: `Mod.entry` on a function's argument, not only on the
  turns left.
- A call for each entry costs a jump there and back, some 30 gas; the
  entry read where it is used needs `pick` on a node, one line of
  `evalNode` changed, **trusted**. Not proposed: gas, later.
- The windows whose digit is 0 are multiplied by (1, 0): 4 products
  on residues where the Solidity skips. With the count the
  configuration's (an index of the first layer has four windows that
  can be other than 0, the last layer's three) no turn is wasted on a
  window that is always 0.
- Second user: D of the candidates (a table of points read by bits of
  a scalar).

### The channel

- Its state is two words. Between functions they are arguments and
  results, in a loop two components of the state: the language as it
  is. The draw inside the queries' loop is a hash in a turn, which
  `examples/merkle` has.
- Each `mix` hashes a fixed layout of bytes (64, 40, 44 or 48 bytes; a
  draw 37): `hash` with cuts, as it is.
- The 17 sampled values mixed at once are 304 bytes: the digest and
  8.5 words of calldata at an offset computed (the proof's start is
  the call's). `hash` on `read` nodes with a last cut of 16 bytes: as
  it is.
- **A hash of a length the call gives**: the last layer's
  coefficients, `n` of them with `n` a power of two up to 2^l (16, or
  64 for `l = 6`). Taken as a choice of K0 among the lengths, five or
  seven hashes of fixed lengths of which one runs: no change to any
  file. The Merkle leaves are fixed lengths too (4, 32 and 64 bytes
  here; a tree's columns times four in Tornado, read as calldata
  words).
- Not proposed: a hash node whose length is a node. It would be six
  lines of `Lang.lean` (**trusted**), a write of calldata of a length
  computed in the checker's memory, and a rule of `cbytes`' size.
  Nothing in the three verifiers needs it once the choice is there.

### What the walls change, together

| | `Lang.lean` | `Plain.lean` | `Evm.lean` | `Check.lean` | `Refine.lean` and the proofs |
|---|---|---|---|---|---|
| an array, with a count | about 25, **trusted** | about 8, **trusted** | 0 | 80 to 120, a new kind of place | 400 to 700 of proof, 150 to 300 for a call, 150 to 250 of `Refine` |
| a choice of values in a turn | 0 | 0 | 0 | 0 | 40 to 80 |
| a revert in a loop | 0 | 0 | 0 | 0 | 0 |
| a loop until | about 8, **trusted**, inside `turns` | 5, **trusted** | 0 | 0 | 100 to 170 |
| a table at a number | 0 | 0 | 0 | about 15 | about 60 |
| the channel, a hash's length | 0 | 0 | 0 | 0 | 0 |

A person reading the verifier's theorem reads 13 lines more of
`Plain.lean`: `at`, `put`, `zeros` and `iterateWhile`. A person reading
a `Build` kernel reads 33 lines more of `Lang.lean`. The model stays on
the safe side in each: an index is never outside its array, a loop
until has a count it cannot pass, and nothing is modelled of an
instruction that is not there today.

## Scale

### A wide state

Measured on `hash2`'s artifact (`evmrun prof` on `hash2.hex` with
three words; the user's figures agree): of 36,000 gas, 919 MSTORE
7,163, 2,468 MLOAD 7,404 and 3,367 PUSH2, the addresses, 10,101 are
24,668, 69%; the arithmetic is 7,943 and all DUP, SWAP and POP 1,894.
Of the MSTORE's 7,163, 4,406 is memory growing (`hash2.gas`): each of
the 919 values has 32 bytes of its own, 29,408 bytes in all.

How many must leave the stack, counted from the lowered form
(`tools/live.pl` on `hash2.ir`, in the order it is written; a value
with no reader, a constant and a calldata word not counted): 2,030
computed values are read, at most 31 alive at once. Held in a set of
C places with the one read furthest ahead leaving first:

| Places | Values that leave | Reads that bring one back |
|---|---|---|
| 12 | 260 | 340 |
| 14 | 170 | 213 |
| 16 | 73 | 87 |
| 17 | 34 | 34 |
| 20 | 10 | 10 |
| 32 | 0 | 0 |

So for this order 73 values in memory are enough where 919 are stored
today, and 87 loads where 2,468 are made: about 1,000 gas of memory
for 24,668. This is a bound and not a layout: the 16 places are the
stack's reach, not a set to pick from freely, and a value kept on the
stack costs DUP and SWAP that memory does not. An estimate of the
whole, from 1.5 moves an operation (today's artifacts of field
arithmetic run between 1 and 2): 7,943 of arithmetic, 1,242 of
constants, about 9,000 of moves and 1,000 of memory, 19,000 to
20,000 gas for 36,000, where the baseline's hash is 34,926 inside the
pool.

What to change, in order of what each is worth:

1. **Which values go.** `--spill N` takes the N values read most, and
   the build needs N at 1,000 because the choice is made before the
   layout and by a count of reads. The choice belongs in the layout:
   where an operand is out of reach, the value on the stack read
   furthest ahead is stored. From the table, 73 for 919. This is the
   optimizer alone (`Builder::spilled`, `emit_shaped`); the checker's
   rules for a store and a load at a literal place are the ones used
   today.
2. **A place used again.** A value's 32 bytes are free after its last
   read. With places reused the memory is some 40 words and never
   grows past them: 4,406 gas less today, and nothing once 1 is done.
   The checker's memory is a list of writes, the latest first, and a
   second write to a place is found before the first: nothing to
   prove, but the list is as long as the writes made, which is what
   the proof file's time follows (below).
3. **The same in a kernel that has a loop, a branch or a function.**
   `--spill` is refused there, and `layout.md` records why it was
   left: which values to keep did not carry over (a call's operand
   kept in memory broke the build). The verifier needs it: K0 holds
   about 25 words across its steps. A value alive across a call or a
   loop and not read by it is the case to take first, since the
   callee's region and the loop's kept writes (`Kept`, `memKept`) are
   the rules that say such a word is still there.

**Why 919, by the code (2026-12-09).** Three limits of the search, in
the order they are met:

- The scheduler has no store of its own. Where an operand is past the
  reach of a swap it gives up (`codegen.rs`: "no stack arrangement
  within reach"), and nothing in the layout sends a value to memory at
  that point.
- So the set is chosen before any layout (`structured.rs`, the end of
  `emit`): the computed values read twice or more, most read first,
  and the first N of them. Alone the search tries N from 1 to 16 and
  none builds; `hash2` is built with `--spill 1000`, which takes all
  919 there are. A value read most is the one a stack keeps cheapest,
  so the order is the wrong way round for a small N.
- A value of the set is stored where it is made and never lies on the
  stack, and has 32 bytes no other takes: every read is a PUSH2 and
  an MLOAD, and memory grows to 29,408 bytes (4,406 gas).

**A layout by hand, measured.** `tools/lay.pl` (held out, scratch
Perl) lays `hash2.ir` out in the order it is written with C values on
the stack: where one more is made, the value read furthest ahead is
stored, at a place taken again once its value is read for the last
time; a constant is pushed where it is read. It writes a code and a
plan. `evmrun diff artifacts/hash2.hex out/hand/hash2-C.hex 0 0
00000000 in:out/hash2-canon.txt in:out/hash2-edge.txt`, 6,132 inputs,
all agree:

| | Size | Gas | Stored | Loads |
|---|---|---|---|---|
| the artifact (`--spill 1000`) | 17,524 B | 36,000 | 919 | 2,468 |
| by hand, 12 on the stack | 9,431 B | 21,917 | 247 | 379 |
| 13 | 9,044 B | 21,161 | 202 | 314 |
| 14 | 8,674 B | 20,519 | 158 | 236 |
| 15 | 8,301 B | 19,898 | 114 | 157 |
| the baseline's hash inside the pool | | 34,926 | | |

At 15 the memory is 14 words. The estimate was 19,000 to 20,000; the
bound's 73 at 16 is not reached because an operation's two operands
and its result need room among the 16, so 15 is the most the script
keeps. The script does not search: no order but the source's, no
value kept by a DUP where a store is dearer.

In the two callers (`evmrun diff` of `Hash2Inside` and `Hash2Asks`
with the code at its address, 5,000 inputs; `prof` on the pool's
scenario, the same roots):

| | Baseline | The artifact | By hand, 15 |
|---|---|---|---|
| one hash asked by a contract | 40,420 | 39,010 | 22,908 |
| `deposit()`, the first | 926,137 | 930,355 | 608,315 |
| `deposit()`, the second | 888,997 | 893,209 | 571,169 |

The row that lost wins by a third: 16,100 a hash over the 20 of a
deposit.

`Gen` and the checker follow the layout at 15 with no new rule: the
code and the plan the script wrote, with the artifact's own lowered
form and facts, are accepted by `Gen` as it is, and the file it
writes is checked by the kernel (`Hash2Hand.lean`, 2,819 lines for
the artifact's 2,915; its build 92 s; `Gen` and the build 103 s, peak 3,400 MB), `runs` for every
call. A place of memory written a second time is followed as the
paragraph above expected. So this is the optimizer's work alone.

Built the same day: the optimizer lays `hash2` out at 19,217 gas and
7,191 B, proved (`layout.md`, "A value sent to memory while the stack
is laid out: built"). Item 1 above is done for a kernel in a straight
line, item 2 with it; item 3 is not.

### The reader

Measured on the Tornado evaluator written whole (`checkOods`, 20,120
bindings: 10,036 sums, 6,628 products, 1,976 negations, 2,128 word
operations, 125 reads of the call's data, 11 requirements), each
statement of `plain_kernel` alone in a file of its own, one process at
a time under the watch at 8 GB, and once more at 12 GB where it was
killed (`tools/reader-probes.zsh`, `log/probe8-*.log`,
`log/probe12-*.log`):

| Statement of `plain_kernel` | Result |
|---|---|
| following the function (`reify%`, nothing compiled) | 14 s, 1.36 GB |
| `f.read` compiled, with `maxHeartbeats 0` | 31 s, 2.39 GB |
| `f.link`, one `kernel_rfl` | killed past 8 GB after 38 s (8.20 GB); at 12 GB it passes, 65 s, 11.22 GB |
| `f.checked`, `Prog.checked` by `decide +kernel` | not finished after 690 s, 8.03 GB at its most, stopped by hand under the limit: its end is not known |
| `hash2` with its state a list, whole | killed past 8 GB after 37 s (8.30 GB); at 12 GB it ends after 396 s, 9.82 GB, with the reader's message: `Lean's kernel did not finish an equation in 120 s (set_option adder.kernelSeconds)` and its hint about a constant written second |

So the compiler is not what takes the memory: it needs the heartbeats
lifted and nothing else, and `testing.md` said otherwise from a run
that had died later, in the link. The link is 11 GB for 20,120
bindings where `hash2`'s whole read is 2.44 GB for 2,006, and the
check that the body is well formed is slower than the link: 690 s and
not done, where `hash2`'s whole read is 9 s. For ten times the
bindings that is past a hundred times the time, so `Prog.checked` as
the kernel evaluates it is not linear; where in it was not looked
for. With a list for a state the reader does follow the function, and
it is the link that does not end; the hint is general (the tuple
source also writes its constants second and is read in 9 s), so the
list is the cause as far as these runs say, and why is the copying
below, not measured.

The design, whatever the figures:

- **`f.read`'s heartbeats.** `declare` sets `maxRecDepth` for its
  definitions and not `maxHeartbeats`; the compiler passes 200,000 on
  a body this long. One line of `Read.lean`. Not compiling it at all
  (the modulus is in the term, and `Prog.checked` is proved by the
  kernel anyway) saves 17 s and 1 GB here and is ten lines.
- **`f.checked` in pieces, or linear.** It is the slowest statement
  and the least understood. First find what in `Prog.checked` walks a
  list (a profile of the kernel is not to be had; the function is 60
  lines of `Expr.lean` to read), then either a `Trie` for what it
  looks up, as `kernel-check.md` asks of every lookup, or the check
  stated per piece with the link.
- **The link in pieces.** `f.link` is one `kernel_rfl` that unfolds
  the whole body against the function. The reader already reads a
  `@[plain_fn]` function once and links it alone; a body that calls it
  links against the call. So a function written in functions is linked
  in pieces today, and what is not is a body with no function in it
  (`hash2`, 2,006 bindings in one piece) and the kernel with every
  function written out (`f.placed`, read again whole).
  - The verifier does not need the second: it is built with its
    functions kept. `plain_kernel f called` is the form.
  - For a long body with no function of its own, the reader cuts: a
    run of bindings that reads at most 16 earlier values and leaves at
    most 16 becomes a function of the reader's own making, linked
    alone, and written out again in the kernel by a theorem about
    `Prog` (a call of a body is the body on the arguments:
    `applied`), not by reading. The theorem is of `Expr.lean`'s kind
    (`denote_plain`, `outcome_plain`); 150 to 300 lines, counted from
    the size of the functions' part there.
- **A state as a list.** The reader follows the function as Lean
  evaluates it, and a value with no name is copied into each term
  that reads it. A list's elements are such values. With arrays in
  the language the list is `at` and `put` on a state, which the
  reader binds; until then a state is a tuple with a `let` for each
  value, as `examples/poseidon2` writes it.

### A function past 24,576 bytes when written out

The Tornado evaluator written out is 20,120 bindings; at `hash2`'s
8.7 B and 18 gas a binding that is 175,000 B, seven times a contract,
whatever the reader does. It is built in functions and loops:

- The product of two elements, the inverse and the linear layers are
  functions. The state of 16 elements is an array of 64 residues; the
  layers are loops over its lanes; the constraints are a loop over 16
  lanes that folds each into the accumulator. This is the Solidity's
  own shape (`for (i < 16)` three times, `for (k < 14)`), not a
  rewriting of it.
- State between calls is the array's stretch in memory: a callee
  reads and writes it in place. What crosses on the stack is an
  index, the accumulator's four residues and a return address.
- An element as four residues, against the baseline's one packed
  word: a product is 16 products and about 12 sums of residues. With
  the reductions the optimizer already delays (MUL and ADD on words,
  one MULMOD or a MOD where a residue is needed), about 16 x 5 + 12 x
  3 + 4 x 8 = 148 gas of arithmetic, and its eight operands and four
  results where they live: on the stack 24 to 36 more, in an array 8
  x 6 + 4 x 6 = 72 more. 170 to 220 gas a product, estimated. The
  baseline's `QM31.mul` is 489 by its own micro-benchmark, which
  includes the benchmark's call. A sum is 4 ADD and a reduction each,
  some 45 gas where the packed form is one ADD and a correction.
  Where this loses is the sums and the copies, not the products.
- A call costs about 30 gas (two jumps, the address, the moves): a
  function for a product, not for a sum.

### The proof file

Measured: `hash2`, 17,524 B, 276 s and 3.39 GB. For its size that is
five times T4's (16.3 kB, 51 s, 3.6 GB in `kernel-check.md`). The
difference is the memory the checker remembers: 919 writes, each walked
by every read that follows. Not measured where in the file the time
goes; that is the first cheap test below.

For the whole verifier, an estimate from two rates: T4's 3.1 s a kB
(code with no memory to speak of) and `hash2`'s 15.8 s a kB (the worst
there is). A verifier of 20 to 28 kB is 60 to 90 s at the first and 5
to 7 minutes at the second, and `make check` would add that to its 336
s. Arrays are stretches, not writes, so a loop over an array should
check at the first rate; that is an assumption until a kernel under
`tests/` shows it.

What keeps it down:

- A function's code is proved once (`fn<i>_returns`) however often it
  is called, and a loop's turn once. The verifier is some 25 functions
  and 30 loops: its proof is that many pieces, none long.
- One generated file for a function, not one for the artifact. The
  largest process is then the largest function's, and the files build
  one after another under the watch. `Gen` writes one file today.
- Spilled values by the layout (73 writes for 919) shorten the list
  every read walks. `memSub` lets a state drop writes it no longer
  reads; the generator can drop a place's write when the place is
  used again.

## The stages

Each ends with a piece that is built, proved and compared with the
baseline's same piece, called directly and with the losing rows
beside the winning ones. Lines are of Lean and Rust together, without
generated files. The first figure is counted from the sizes named;
the second is doubled, since the estimates so far have come to about
half of what was written.

| | Stage | Built and proved at its end | Compared with | Trusted | Lines, counted | Doubled | Counted from |
|---|---|---|---|---|---|---|---|
| 1 | The reader's heartbeats and its `checked`; values leave the stack by the layout, places used again | `hash2` again, unchanged source | 34,926 in the pool, 40,420 behind a function | none | 300 to 500 | 600 to 1,000 | `Prog.checked` and its proof in `Expr.lean`; `Builder::spilled` and `emit_shaped` (150 to 250 in `layout.md` for way a) |
| 2 | A choice of values in a turn; a table at a function's argument; QM31 on residues as functions | `point` (`indexToPointFast`), `qmul`, `qinv`, `foldPair` | each library function behind an external function | none | 250 to 450 | 500 to 900 | `cstore` and `cstore_next` (13 and 61); the reader's `Mod.entry` |
| 3 | A loop until | `drawFelt`; then steps 1 to 6 of K0: the transcript and the constraint check | the same prefix of `verify` in a harness written here (17,218 + 20,980 gas and the commitments) | `Lang.lean` 8, `Plain.lean` 5 | 270 to 450 | 550 to 900 | `control-flow.md`'s count |
| 4 | An array in a loop's state, with a count | the queries: sampled, sorted, duplicates dropped; `batchInv` | `_sampleQueryPositions` (24,320 to 51,209), the two batch inverses | `Lang.lean` 25, `Plain.lean` 8 | 900 to 1,400 | 1,800 to 2,800 | `memory.md`'s third shape (80 to 120 and 400 to 700), `Refine` 150 to 250, the reader's `Tup` and the optimizer 250 to 350 |
| 5 | An array through a call; values kept in memory in a kernel with calls and loops | `merkle`: the trace's paths, a tree | `verifyTraceFromCalldata` (316,649 to 600,069 for three) | none | 400 to 700 | 800 to 1,400 | `Call.lean`'s memory (124), way a of `layout.md` |
| 6 | Nothing new in the language | `answers`; `friLayer` with `rebuild`, `fold`, `evalLine` | quotients and FRI by stretch | none | source only: 400 to 600 of Lean | 800 to 1,200 | the Solidity's 600 lines for the same |
| 7 | One file a function in `Gen`; the cut in two contracts if it does not fit | `WideFibVerifier.verify`, whole, on the four fixtures and on changed proofs | 1,364,723 to 3,261,271 | none | 200 to 400 | 400 to 800 | `Gen.lean`'s writer of a file |
| 8 | The evaluator in loops over an array; `computeMultiPointFriAnswers` | `Poseidon2TornadoVerifier`, with its evaluator a contract | 2,330,568 | none expected | not counted | | |
| 9 | The precompile, if the Blake2b pool's hash is wanted; the two TinyVm evaluators | the two TinyVm verifiers | 3,224,526 and 5,270,963 | `Evm.lean` if the precompile | not counted | | |

Stages 1 to 7 are 2,700 to 4,500 lines counted and 5,400 to 9,000
doubled (the sums of the columns, to the hundred), of which the trusted files gain 46.

The order is by what the next piece needs, with the scale first
because every later piece is checked through it: a proof file at
`hash2`'s rate would make each later stage's `make check` minutes
longer. Stage 4 is the large one and the only one with a new kind of
place in the checker; stages 2 and 3 are small and each has its
second user already in the repository or held out.

### The order from 2026-12-09

Decided after stage 1c and the reading of a verifier assembled by hand
(`layout.md`, "Against code assembled by hand"). It replaces the order
of the rows above where they differ:

1. Control flow in a turn: an `if` as a jump, a loop on its side of a
   branch, a way out of the middle of a turn and a REVERT in place
   (`control-flow.md`). A function that fails, called from a turn, and
   a loop with no count are after it.
2. The stack of a wide state: `hash2`'s 919 stores.
3. Arrays, with the fact `x + c ≤ y` between two values.
4. Values kept in memory across a branch and a call, with
   transformation c: calldata copied once, the unchanging part of a
   hash's input written once.
5. Transformations a and b: a loop of a small count entered in the
   middle of its copies, a loop of a constant count written out. The
   check of a code of 20 kB is probed when b is next.

The condition for 5, fixed now: `examples/sphincs` written with plain
loops (a chain a `for`, a tree's levels a `for`, no `chainBlock`) must
cost the same gas as the source shaped by hand that is there, or
less. Until then that source's shape is an open defect
(`testing.md`).

### The three assumptions that would hurt most

1. **A stretch can be checked at a loop's cost, not a write's.** The
   checker's memory is a list walked at each read, and the kernel
   keeps what it computes. If a read of an array of 128 words costs
   what 128 writes cost, the Merkle layer's turn (six accesses, two
   arrays) checks slowly and the verifier's proof with it. Cheapest
   test, before any rule is proved: `Seg` given the stretch
   constructor in a scratch copy of `Check.lean`, `wordTag` over it,
   and one `decide +kernel` of a turn with six accesses to arrays of
   32 and 128, timed. A day, and nothing in the repository.
2. **The hot turn is not dearer than the Yul.** The Merkle layer and
   the last layer's polynomial are half the gas. A turn here pays a
   mask at each access, a choice of values where the Yul jumps, and
   four residues where the Yul has a word. Cheapest test: the Merkle
   layer's turn written by hand in the instructions the optimizer
   would emit, run in `evmrun` against the baseline's gas a node
   (382,067 over the nodes of that proof, counted with `prof`'s
   lines). Half a day. If it loses by much, the choice of the mask
   over a bound, and of a choice of values over a branch, are the two
   things to look at again, before stage 4 and not after.
3. **The proof file's time follows the writes remembered.** The
   estimate of `make check` and the worth of stage 1 for the proof
   both rest on it. Cheapest test: `hash2`'s proof file built with
   the segments timed (`set_option profiler true`, one run, 5
   minutes), and the same artifact at `--spill 3000` if the bytes
   differ. If the time is elsewhere (the facts, the table), stage 1
   helps the gas and not the check, and the per-function files of
   stage 7 move up.

**Stage 1c as built, 2026-12-09.** In three commits: the reader of
`do` (1c-1), `for` over a range (1c-2), `break` and `throw` in a turn
with the code that leaves the loop (1c-3). The records are
`reader.md` (a function written with `do`; a `for` over a range; a
`for` a turn may leave) and `control-flow.md` (a loop the code leaves:
the two rules, the tamper cases, the table of gas with every losing
row). No trusted file changed, and every artifact there was is the
same byte for byte.

What the three functions of the stage showed, each in its library's
shape, proved, and run against its library on 5,000 calls or more:

- `rpow` (Solady): 2.1 to 3.3 times the assembly, a turn 473 gas for
  131 or 228. A turn computes every side and chooses by masks.
- `drawTwoSecureFelts`: 847 gas for 785 as a contract of its own, a
  turn 695 for 345; inside the verifier the library's draw is 498 gas
  (146 instructions, `log/verify-tinyb2-lines.prof`). The `for` is of
  2^32 turns and fails with no bytes after them, which the statement
  says: the library would hash the same bytes again.
- `_verify` (zk-kit): a level 24,072 gas for the library's 19,405 to
  19,501 and `examples/imt`'s 12,139, because the `if` on the index
  has a hash on each side and a turn makes both calls. It leaves the
  loop at the level that fails, so the three rows that lost by every
  level hashed lose by 0.3 to 6.6 percent now, and the paths that
  return lose from depth 16 on.

So flag and mask is enough to read and prove these and not to win
them: what stage 4 gives (a jump for an `if` that does work) is what
each of the three waits for, and `_verify` waits for it most. Lines:
1c-1 `Do.lean` 1,328, `Read.lean` 380, `ReadTest.lean` 130; 1c-2 407,
180 and 85 with `For.lean` 82; 1c-3 1,010, 123 and 54 with
`Loop.lean` 182, `Refine.lean` 89, `Gen.lean` 181 and the optimizer's
159: 4,390 in all, where 1,400 to 2,600 and the optimizer's 300 to
600 were estimated.

Others, smaller: that the code fits one contract (known at stage 6,
and the cut is designed); that a function called by a turn may branch
(not needed for WideFib); that the reader can work out Tornado's
batches (stage 8).

### What the theorem of stage 7 says

`wideFib_bytecode : Runs cd wideFibCode (verify config cd)` for every
call `cd`, with no hypothesis: run on any calldata, the code returns
what the Lean function `verify config` returns and reverts with the
bytes it reverts with. With the cut, two such theorems and a Solidity
joint that is read.

It does not say:

- that `verify config` is the Solidity's `verify`. That is runs alone:
  the four fixtures, proofs changed to reach each of its errors at
  least once, random changes, each compared to the byte of the return
  and of the revert data;
- that a proof accepted is of a true statement: the verifier's
  soundness is the protocol's, and nothing of it is stated in Lean;
- anything of Keccak-256: the hash is a parameter (`Chain`);
- which error comes first where two are present, beyond what the Lean
  function says: it is the Solidity's order by runs;
- the gas of a call, or that a failing call stops as early;
- a call the Solidity would answer only past 2^32 draws;
- another configuration: one artifact, one value of `config`, and the
  constructor's checks of it are a `decide`;
- the selector: the kernel does not look at it, as no kernel here
  does.

## e-7d — Scalar frame placement and hot loop schedules

**Watchdog** — zero kills or stops, no memory retry. Sampled peaks
were 5,192 MiB per process (`AllUpPG28Part10`), 8,965 MiB for a single
command tree (`endCheck`) and 9,707 MiB across concurrent trees
(`fullPG26s`). These are the maxima of fields 7, 9 and 11 in
`/tmp/adder-dx/e7d/runs.txt`. Eleven development runs returned errors
before corrections to proof states, jump literals or generator invocation.
Two additional stock generator probes refused alternate layouts.
All selected proof modules and all final gate commands succeeded.

### Execution results

The two selected production runtimes beat the direct solc measurements by
102,399 and 7,232 gas. The Goldilocks3 margin is 0.32%. The new targets
of 930,000 and 2,000,000 are still 25,050 and 265,747 gas away. The
stretch targets of 900,000 and 1,900,000 are also unmet. Both fit the
24,576-byte code limit. The direct baselines and previous columns below
are carried forward from e-7c. Gas is execution only.

| Fixture | Previous gas | Selected gas | Previous B | Selected B | Direct solc | Foundry limit |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 982,953 | 955,050 | 18,618 | 21,534 | 1,057,449 | 1,076,939 |
| PG28 | 2,287,693 | 2,265,747 | 20,908 | 20,874 | 2,272,979 | 2,289,962 |
| F24 | 1,038,092 | 1,007,906 | 18,611 | 21,527 | — | — |
| F24s | 1,230,284 | 1,200,731 | 18,611 | 21,527 | — | — |
| PG26 | 2,465,782 | 2,441,981 | 20,929 | 20,894 | — | — |
| PG26s | 2,538,705 | 2,515,645 | 20,929 | 20,894 | — | — |

`ruby pureSuite.rb` compared return or revert status and exact bytes
against the Solidity revm reference files. Fr255 matched 141/141
(46 entries, 3 getters, 11 constructors and 81 units). Goldilocks3
matched 291/291 (60 entries, 57 getters, 13 constructors and 161 units).
The configured entries, companion configurations and separate harnesses
together cover those suites. An individual entry does not run the whole
suite. Only F27 and PG28 have new end-to-end proofs here.

### Attribution

| Variant measured on the named fixture | Gas | Bytes | Gas change from preceding row of that family |
|---|---:|---:|---:|
| F27 e-7c | 982,953 | 18,618 | — |
| F27 extra scheduling search | 981,493 | 18,609 | −1,460 |
| F27 also rematerialize literals in inner turns, selected | 955,050 | 21,534 | −26,443 |
| PG28 original shared frames, e-7c | 2,314,236 | 19,576 | — |
| PG28 original shared frames, extra scheduling search | 2,295,246 | 19,547 | −18,990 |
| PG28 also apply frame plan, selected | 2,265,747 | 20,874 | −29,499 |

The e-7c PG28 headline already used a privately edited sharing annotation.
Applying the plan to the unedited source produces that same graph. The
net gain against that headline is 21,946 gas. The frame savings above
use the same scheduling search on both sides. They cannot also be
credited against the e-7c headline.

The Rust planner reads the first export and frame names. It scores
straight scalar leaves by repeated arithmetic uses of a parameter,
estimated expansion bytes and expected visits at each loop depth.
It groups sites of the same helper at the same depth. The expansion
budget is an estimate, with the actual EIP-170 check on the linked
hot layout. The second reader pass accepts a name or a minimum-depth
suffix such as `@1`. The mixed-depth regression checks that setup
keeps a call, the loop expands it and the source link still checks.
PG28's 4,000-byte budget selected `G.mulBase` at every site, with the
remaining frames shared. This is a two-pass export. The e6d source file
and its annotations are unchanged. This restores the full annotated
configuration without repeating the private e-7c edit.

On the same compiler, the fully shared PG28 trace shows 4,823 frame
entries, including 1,442 calls to the selected leaf. The planned trace
has 3,381 entries. The calls bucket falls from 116,064 to 81,456 gas,
with 5,109 gas added elsewhere. Body 104 before expansion corresponds
to body 103 after it. That loop fell from 396,321 to 370,209 gas
over 1,088 visits. Body 97 became 96 and fell only from 172,941 to
172,584 gas. Its helper gas dropped from 129,115 to 101,983, while
inlined arithmetic and additional spills absorbed most of the saving.
The count of PUSH2 instructions immediately before memory operations
there rose from 238 to 714.

The hot scheduler compares pressure variants on short straight runs
including the cost of restoring the required stack. Short leaf functions
also try a wider search with strict ordering on and off. These trials
share one scheduling row above. A separate option lets a turn use
immediate constants instead of reloading pooled values. F27 body 67
eliminated 2,142 pushes of memory offsets over 1,071 visits. Total
F27 PUSH2 immediately before a load or store fell from 14,651 to
6,874. Moving a spill below 256 would save one code byte per push,
with identical opcode gas for PUSH1 and PUSH2. The selected change
eliminates the load as well. No loop-carried byte-offset induction
or new region coloring was applied.

| Body | Selected PCs | Visits | Gas before → after | Stack gas before → after | Shared helper gas after | Unchecked / total |
|---|---|---:|---:|---:|---:|---:|
| F27 67 | 17301-17395 | 1071 | 108460 → 99892 | 52581 → 50439 | 0 | 1/1 |
| F27 38 | 10325-10457 | 298 | 92304 → 92304 | 43504 → 43504 | 0 | 6/6 |
| F27 34 | 9525-9657 | 298 | 92304 → 92304 | 43504 → 43504 | 0 | 6/6 |
| F27 60 | 15725-15857 | 247 | 76517 → 76517 | 36054 → 36054 | 0 | 6/6 |
| F27 57 | 14577-15059 | 119 | 61319 → 57749 | 31841 → 31841 | 0 | 1/6 |
| F27 41 | 10826-10990 | 356 | 63401 → 61907 | 29677 → 29677 | 0 | 0/0 |
| F27 56 | 13967-14131 | 307 | 54320 → 53051 | 25404 → 25404 | 0 | 0/0 |
| F27 54 | 13726-13872 | 136 | 35632 → 35224 | 18088 → 18088 | 0 | 2/3 |
| PG28 103 | 17690-17801 | 1088 | 373473 → 370209 | 197030 → 193766 | 153408 | 1/1 |
| PG28 96 | 16322-16655 | 119 | 173655 → 172584 | 94792 → 93721 | 101983 | 2/5 |
| PG28 18 | 2937-3005 | 192 | 129612 → 126732 | 71496 → 68616 | 95808 | 4/4 |
| PG28 78 | 12889-12959 | 136 | 100521 → 99297 | 54910 → 53686 | 75752 | 1/2 |
| PG28 75 | 12260-12352 | 323 | 70703 → 67150 | 39831 → 36278 | 0 | 1/2 |
| PG28 76 | 12429-12521 | 204 | 44761 → 42517 | 25194 → 22950 | 0 | 1/2 |

Per-body gas includes shared arithmetic charged to the innermost active
caller. The per-body stack column includes pushes, DUP, SWAP and POP.
The separate prof stack category below excludes pushes. The static access counts use the same masking heuristic as e-7c.
All three F27 tree loops already have six unchecked accesses. PG28 body
103 still executes packed arithmetic with shared helpers on each turn.
Its 153,408 helper gas includes the arithmetic itself. Removing all
81,456 gas classified as calls across PG28 would still leave 184,291
gas to reach 2,000,000, assuming everything else stayed fixed.

| revm metric | F27 e-7c → e-7d | PG28 e-7c → e-7d |
|---|---:|---:|
| Stack shuffling | 311,500 → 306,928 | 754,210 → 732,264 |
| PUSH2 gas | 86,457 → 63,126 | 96,546 → 96,546 |
| Compute | 356,042 → 332,711 | 832,125 → 832,125 |
| Needed copies | 259,565 → 259,565 | 697,306 → 697,306 |
| Other copies | 174,693 → 170,121 | 426,002 → 404,056 |
| Branches and loops | 192,437 → 192,437 | 250,804 → 250,804 |
| Calls | 216 → 216 | 81,456 → 81,456 |
| Gas after hash 300 | 707,400 → 689,937 | 1,754,700 → 1,738,244 |

`prof` and `split` use overlapping categories. Only the five rows from
compute through calls form an additive breakdown. The four earlier
`stretches` buckets through hashes 10, 100, 200 and 300 consumed
77,576 / 119,832 / 33,821 / 33,884 on F27 and
375,710 / 83,847 / 33,740 / 34,206 on PG28.

### Deeper inlining trials

The most frequent remaining helper in the measured PG28 trace was
`G.add`, with 1,858 entries. Its unpacked operands pass through masks
and shifts, so the planner's direct arithmetic use test skips it.
These two trials **manually supplied a depth threshold to the reader**
alongside the compiler-selected plan. They keep the source annotations
unchanged. Neither trial enters The bar.

| Additional option | B | PG28 gas | Calls gas | Body 103 gas | Source link s / MiB | First stock generator refusal |
|---|---:|---:|---:|---:|---:|---|
| `G.add@2` | 21,354 | 2,161,441 | 44,928 | 278,817 | 57.6 / 2,642 | LT at PC 14,620 |
| `G.add@1` | 24,140 | 2,150,034 | 36,960 | 278,817 | 59.3 / 2,674 | LT at PC 17,406 |

Expanding six nested sites saved 104,306 gas for 480 B. Extending
the threshold to single loops saved another 11,407 for 2,786 B.
The two choices eliminate the helper in body 103, which accounts for
91,392 gas of either saving. Each source `.outcome` printed only
`[propext, Quot.sound]`. Both linked exports compared equal to the graphs
used for measurement. Substituting each candidate into the PG28 slot
gave 291/291 agreement across the Goldilocks3 suite. Both code layouts
reach the packed-copy clamp with `.is 39` and `.len 72` on the stack
and no remaining witness for the comparison. The stock generator cannot
reconstruct the specialized continuation here. Neither alternate runtime
has a full `Runs` proof or a full tamper result.

`bash moreframes.sh` in the private directory exported both graphs,
compiled with the PG28 flags and measured `evmrun split`. For each
`d` in 1 and 2, the other commands were `ruby extraSuite.rb "$d"`,
`lean -s 65536 -o "ProbeDepth$d.olean" "ProbeDepth$d.lean"`,
`lean --run "ExportDepth$d.lean"` with output compared against
`extra/PG$d.graph`, and `lean -s 65536 --run "GenDepth$d.lean" modules
"AltPG$d" extra/PG$d.{hex,facts,plan,low} 155000`. Body gas comes from
`evmrun trace "extra/PG$d.hex" "$(cat out/PG28.txt)"` followed by
`ruby hot.rb "PG$d" extra "extra/PG$d.trace"`.

### Separately checked stride certificates

A right shift proved twice the count at most the array length on
entry. At the back edge the bounded search could lose the scaled
inequality when a store changed the node naming the array. With
`--hot 1 --stride-bounds 1` the compiler follows the stored array's
length equality and combines existing facts directly. For a live
turn with `1 ≤ r ≤ n`, `k*n ≤ len` and `0 ≤ j < k`, this pays for
`k*(n-r)+j < len`. The scaled proof includes subtraction safety and
the positive turn count. The same Lean checker validates each premise.

| Alternative | Gas | Bytes | Body | Body gas | Unchecked |
|---|---:|---:|---:|---:|---:|
| F27 stride | 949,933 | 21,520 | 57 | 52,632 | 3/6 |
| PG28 stride | 2,260,987 | 20,861 | 96 | 167,824 | 4/5 |

The alternative fixture replay also matched 141/141 and 291/291 with
the two named runtimes substituted. `Stride.lean` read the production
facts with `GenArr.parseBounds` and generated checks of the two loop
entries, preservation and each available access, including refusal of
empty evidence. These checks do not constitute full Runs theorems for
the alternative bytes. The bar uses the fully composed builds above.

The row reads in PG28 bodies 75, 76 and 78 need a lower bound on the
dynamic row storage relative to the outer row number. The fixed
weights are already covered. F27 body 57 still needs the outer phase
bound for the small tables and its combination with the halved count
for the powers table. PG28 body 96 retains the offset row read. In
F27 body 54 the current position can reach the end of the array, so
an unconditional read cannot rely on a later branch test. Full guard
coverage for those bodies remains open.

### Other workloads

`more.sh` compared the prior bytes and the candidate using `evmrun diff`.
`comp.sh` used beam 3 and nine places for the component graphs after
the broader preset failed to lay them out. Gas below is the reported
mean on matched calls. The plain SPHINCS comparison uses a different
corpus from The bar.

| Workload | Calls | Gas before → candidate | Bytes before → candidate | Result |
|---|---:|---:|---:|---|
| filter-pair | 1,064 | 19,125 → 19,077 | 505 → 503 | regenerated and proved |
| odd-totals | 1,000 | 2,987 → 3,037 | 331 → 277 | slower |
| layer | 5,001 | 1,052 → 1,068 | 158 → 130 | slower |
| externalLinearK | 3,002 | 20,086 → 19,201 | 2,286 → 2,166 | held-out comparison |
| constraintsK | 153 | 189,922 → 175,307 | 18,789 → 17,693 | held-out comparison |
| oodsK | — | — | 30,854 candidate | EIP-170 refusal |
| SPHINCS plain | 6 | 88,520 → 89,804 | 5,459 → 5,562 | slower |
| math words | 5,000 | 233 → 242 | 96 → 99 | slower |
| math muldiv-plain | 5,000 | 359 → 355 | 147 → 147 | loses on capped inputs |

The two additional `muldiv-plain` comparisons with selector `aa9a0912`,
three arguments and 5,000 calls used `cap:0:1000000007 cap:1:1000000007`
and `cap:2:4000000000`. They rose from 147 to 155 and 95 to 98.
Only filter-pair changed in the repository. These hot options permit
tradeoffs and leave the default search conservative.

The repository gate measured 26,031 gas and 684 B for the Solidity
filter-pair baseline against 19,077 and 503 B on the same 1,064 calls.
The comparison is the `Workspace.sol/FilterPair.json` command in
`make -C tests/array workspace`. The check includes
`Arr.filterPair_bytecode` and 128 negative examples in
`formal/FilterPairTamper.lean` under that directory.

### Reproducing the measurements

Run from the repository root with the private data in place. The watch
script records sampled resident memory in MiB for each command tree
and concurrent watched trees. The private scripts use the environment
below. The earlier configured Fr255 source already uses the modular
exponentiation precompile. PG28 imports the original annotated
`SrcPure` configuration. Both imported source modules are in e6d.

```sh
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
export R=$PWD D=/tmp/adder-dx/e7d S=$PWD/.context/heldout/stark128
export H=$S/e7d C=$S/e7c E=$S/e6e O=$S/e6d W=$D/watch.pl
export A=$R/target/release/adder V=$R/target/release/evmrun
cd "$H"
. ./env.sh
bash prep.sh
bash trial.sh sched PG28 F27
bash lit.sh leaf F27
perl "$W" sharedPG "$A" lean original.graph shared PG28 --shapes 0 --beam 4 --again 0 --moves 3 --swap 6 --places 16 --turn-jumps 1 --hot 1
"$V" split shared/PG28.hex 0 1 in:out/PG28.txt
"$V" trace shared/PG28.hex "$(cat out/PG28.txt)" > shared/PG28.trace
ruby hot.rb PG28 shared shared/PG28.trace
for ext in hex facts gas ir low plan rewrite; do
  cp "leaf/F27.$ext" "out/F27.$ext"
  cp "sched/PG28.$ext" "out/PG28.$ext"
done
bash measure.sh
for k in F27 PG28; do
  ruby hot.rb "$k" out "out/$k.trace"
  ruby hot.rb "$k" "$C/out" "$C/out/$k.trace"
done
bash stride.sh
perl "$W" strideSuite ruby strideSuite.rb
for k in F27 PG28; do
  perl "$W" "genStride$k" "$L" --run Stride.lean "$k"
  bash lean.sh "Stride$k"
done
perl "$W" more bash more.sh
perl "$W" comp bash comp.sh
```

The first export for the frame planner is `original.graph` from
`lean --run ../e6d/ConfirmG28.lean`. In `prep.sh`, `lean --run Frames.lean`
writes the names and `adder frame-plan original.graph "$D/names.log"
4000 --hot 1` supplies the reader option for the second export.
`trial.sh` uses `adder lean out/$k.graph sched "$k" --shapes 0 --beam 4
--again 0 --moves 3 --swap "$swap" --places 16 --turn-jumps 1 --hot 1`
with two swaps on F27 and six on PG28. `lit.sh` adds `--literal-turns 1`.
`measure.sh` applies each selected preset to its companion configurations,
then runs `ruby pureSuite.rb` and, in `out`, `evmrun split "$k.hex" 0 1
in:"$k.txt"`, `evmrun prof "$k.hex" "cd:$(cat "$k.txt")"`, `evmrun
stretches "$k.hex" "$(cat "$k.txt")" KECCAK256 10 100 200 300` and
`evmrun trace "$k.hex" "$(cat "$k.txt")"`. The stride comparison uses
the exact calls from `strideSuite.rb`. The selector-prefixed `diff` in
the exploration script does not replay the original entry calldata.
For filter-pair's previous bytes use the artifact from `85c1f15`.

### Proof audit

`CardF27.verified` proves `∀ cd, Runs cd CardF27.runtime (Outcome.of (runF27 cd))`.
`CardPG28.verified` proves `∀ cd, Runs cd CardPG28.runtime (Outcome.of (runG28 cd))`.
The separate `FinalAudit.lean` imports both entries and checks both
statements. Each `verified` and each kernel `runs` printed only
`[propext, Quot.sound]`. The private split proofs combine generated
certificates with hand-adapted continuation modules. Rechecking covers
the source link, graph rewrites, failure paths, stack states, layout
transitions, relocation, precompiles and final runtime. The stock
generator alone still cannot emit the whole composition.

| Import closure | Modules | `decide +kernel` | Summed s | Process / group MiB | Including tests, modules / decisions / s | Rejections |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 78 | 3,964 | 839.5 | 3,057 / 3,057 | 83 / 4,170 / 845.4 | 670/670 |
| PG28 | 160 | 5,766 | 1,239.4 | 5,192 / 5,192 | 170 / 6,318 / 1,259.0 | 787/787 |

`ruby audit.rb` counts local imports and literal tactic occurrences and
sums the last successful watch time per module. This excludes extraction,
failed drafts, duplicate runs, imported libraries and the cached source
dependencies `CfgF27` and `SrcPure`. Independent jobs overlapped.
The final Card files alone took 1.5 s and 1.4 s at 1,436 and 1,464 MiB
respectively. The local closures already include 464 and 235 negative
examples. The full counts include two checks per entry that accept the
original select and reject a changed condition or swapped arms. Other
checks include trace edits, bounds, copies, descriptor choices, loop
reentry and exits, and 28 F27 precompile checks. Counts refer to
checked examples and do not imply distinct or exhaustive mutations.

For a serial replay in the private directory use `bash replay.sh F27 PG28`.
It walks each `.proofs` and `.tests` list in dependency order, using
`perl "$W" "$m" "$L" -s 65536 -o "$m.olean" "$m.lean"` for each module.
The measured run used the same module commands in parallel where
independent. `ruby closure.rb` checked local output freshness against
sources and direct imports and validated the negative test forms.
`perl "$W" FinalAudit "$L" -s 65536 FinalAudit.lean` checked the joint
import. `ruby audit.rb` compared the Sites code and Card runtime literals
with the measured hex and hashed the decoded bytes.

| Entry | SHA-256 |
|---|---|
| F27 | `45fdf14d322ae77f2526cf74ab507ad069a922d1b7fab330a926dc662167c3e7` |
| PG28 | `2170e29144f7cde10c6bbd79a1f193306bc9c65efdf4e9cb388472a310dd2e89` |

The theorems cover every call in the Lean execution model for the
two configured sources. They leave gas, resource sufficiency, deployment,
the cost model, revm itself, hash and precompile implementations, protocol
security and Solidity equivalence beyond the replayed fixtures outside
their scope. The oracle fields of `Chain` are abstract. The planner,
scheduler and Rust bound search propose choices checked in Lean.

### Regression and reproducibility

`bash recheck.sh` reran the selected commands with the final release
binary into `reproduce` and compared `hex`, `facts`, `gas`, `ir`, `low`,
`plan` and `rewrite` against `out` with `cmp`. All seven matched for
each entry. The fresh builds took 12.7 s at 32 MiB for F27 and 47.5 s
at 48 MiB for PG28. These are process and command group peaks.

The root gate used `bash "$D/gate.sh"` with the exports above. While
the repository check was running, the opt-in stride search and the
mixed-depth test were finalized. The gate's initial Rust test had 170
passes. The separate final Rust test had 171. The selected entry builds
leave the stride flag off. The entry proof closures, fresh Rust rebuilds,
and the byte-for-byte gate are reported separately.

| Watched command | Result | s | Process / group MiB |
|---|---|---:|---:|
| `make test` | passed | 18.0 | 928 / 1,585 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | passed | 658.7 | 3,036 / 8,965 |
| `cargo test --release --workspace` (final Rust test) | passed | 15.9 | 928 / 1,064 |
| `cd formal && lake build Adder.ReadTest` | passed | 13.8 | 2,167 / 2,226 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical | 862.1 | 2,210 / 3,569 |
| `MAKEFILES="$H/Heldout.mk" make heldout LEAN_NUM_THREADS=3` | passed | 176.8 | 3,044 / 5,012 |

The held-out makefile adds a check for the parent stark128 directory
that runs `cd e7d && ruby pureSuite.rb`. The other held-out directories
use their own checks. The compiler changes are in `dbd0e1d`.
`git diff 85c1f15 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
is empty. `git grep -En '\b(axiom|sorry|native_decide)\b' HEAD --
'formal/Adder/*.lean'` and the private proof scan in `audit.rb`
found no matches.

## e-7e — Packed copies, word ranges and literal reuse

**Watchdog** — 0 kills, 0 manual stops. The process maximum was
5,265 MiB (pinned PG28 AllUp part 10), the largest command group was
6,084 MiB (make check), and concurrent watched jobs peaked at 8,327 MiB.
The runs include failed drafts, rejected stack layouts and generator
inspections that intentionally return
`inspection complete` after emitting their traces. None of those exits
count as a completed proof. There was no 12 GB retry. Peak RSS uses
MiB, sampled by `$D/watch.pl` and recorded in `$D/runs.txt`.

| Entry | e-7d gas / B | e-7e gas / B | Gas saved | Below direct solc | Above e-7e target | EIP-170 spare B |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 955,050 / 21,534 | 947,081 / 21,190 | 7,969 | 110,368 | 27,081 | 3,386 |
| PG28 | 2,265,747 / 20,874 | 2,107,254 / 23,260 | 158,493 | 165,725 | 207,254 | 1,316 |

Both builds beat the Foundry limits and direct revm baselines of
1,057,449 and 2,272,979. Both missed the optimization goals of 920,000
and 1,900,000. PG28 spends 2,386 more bytes than e-7d. The chosen
runtimes use stride bounds and literal pinning. Neither uses the
optional algebra flags.

### What changes in the compiler

The default search stays conservative. All three switches below are
opt-in. The evidence for a word rewrite is the node map in `.rewrite`.
Lean checks the justification from the graph. Rust cannot supply an
unchecked range or assert that an operand is a canonical field element.

* `--lanes 1` retains recursive field extraction even when the graph
  pressure estimate would disable it. The existing bit projection looks
  through shifts, masks and disjoint ORs. A new numeric upper endpoint
  also removes masks after bounded sums and products. A low limb bound
  alone cannot justify erasing a shift pair. For example, shifting an
  arbitrary high limb left by 64 discards its top 64 bits. A projection
  must preserve those bits if the replacement still contains them.
* `--lazy-mod 1` examines each operand at a reducing use. For the same
  modulus it can replace an inner ADDMOD or MULMOD with ADD or MUL
  when the raw result fits a word. Each node in a long chain must pass
  independently. Other users retain the original residue. The last
  ADDMOD or MULMOD performs the single remaining reduction, so the last
  sum or product need not fit a word. A standalone MOD disappears only
  under a strict bound or an existing residue rule. The zero-modulus
  case uses the EVM zero result. The 12-level endpoint search can fail
  conservatively on deep terms and unconstrained parameters.
* `--pin 1` gives the scheduler another candidate in straight stretches
  of at most 192 operations with no live spills at entry. It ranks
  repeated literals of at least eight bytes by bit length times avoided
  pushes, excludes relocatable addresses and tries one extra stack
  value. The candidate cannot add a spill or leave the pin live at exit.
  Byte count breaks gas ties. PUSH and DUP each cost three gas here.
  Any gas change also reflects operand scheduling, copies and spills.

`Simplify.upper_ok`, `narrow_ok`, `belowMod_ok`, `congruent_ok` and
`delayed_ok` feed the existing `step_ok` refinement proof.
`cd formal && lake build Adder.AlgebraTest` checks 20 examples, including
overflow, modulus and operand changes, a wrong lane, missing truncation,
jump corruption, byte count and shuffle mutations. Both `step_ok` and
`PackLow.lightBack` print only `[propext, Quot.sound]`.

The old LT refusals at PCs 14,620 and 17,406 occur at the first of
two clamps before a packed hash. `GenArr.ForkBlock.packed` counts decoded
instructions, checks the join and suffix, and takes a proof for the
concrete incoming and outgoing states. `PackLow` now shares the copy
argument across the 42-byte and 43-byte endings. The verifier drivers
still supply the two clamp proofs, loop handoffs and composition of
split modules. Stock generation without those inputs still stops at the
comparison. Stride certificates use the e-7d rules with
`--stride-bounds 1`. No new trusted rule was needed.

### Calling convention and code space

The depth-one trace has 979 entries into scalar frame 1. In
`pinned`, `ruby worker.rb` classifies its 110 input edges at 55 static
sites in `out/PG28.graph`. They come from 42 variables, 35 array reads,
24 calls, eight ORs and one loop result. Eight sites have one directly
packed OR operand and none have two. A three-limb worker would take six
words and return three instead of taking two and returning one. Its top
input slices are unmasked right shifts by 128 and cannot generally be
narrowed to 64 bits. The edge counts are a static assessment only.
No worker ABI was emitted or benchmarked. The selected layouts retain
the existing shared JUMP frames for cold calls. There is no new
cold-block outliner or loop transformation in this stage.

### Production builds and ablations

From the repository root, with the private inputs present, use these
exports. All times and RSS values below are from the local watchdog.

```sh
export R=$PWD D=/tmp/adder-dx/e7e S=$PWD/.context/heldout/stark128
export H=$S/e7e C=$S/e7d E=$S/e6e O=$S/e6d W=$D/watch.pl
export A=$R/target/release/adder V=$R/target/release/evmrun
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
cd "$H"
export KEYS='F27 PG2'
bash trial.sh onlylazy --lazy-mod 1
bash trial.sh onlylanes --lanes 1
bash trial.sh mix --lanes 1 --lazy-mod 1 --stride-bounds 1
KEYS='F27 PG28' bash trial.sh reproduce --stride-bounds 1
KEYS='F27 PG2 PG1' bash trial.sh finalpin --stride-bounds 1 --pin 1
KEYS='F27 PG2 PG1' bash trial.sh all --stride-bounds 1 --pin 1 --lanes 1 --lazy-mod 1
bash pincompare.sh
bash measure.sh
(cd pinned && bash measure2.sh)
```

`trial.sh` watches `target/release/adder lean out/$k.graph "$dir" "$k"`
with `--shapes 0 --beam 4 --again 0 --moves 3 --places 16 --turn-jumps 1
--hot 1`, the row switches, and `--swap 2 --literal-turns 1` for
F27 or `--swap 6` for PG. PG2 and PG1 use the unchanged annotated
source with reader options `adder.scalarFrames true` and
`adder.inlineFrames "G.mulBase,G.add@2"` or `"G.mulBase,G.add@1"`.
The depth thresholds were chosen explicitly. The intermediate PG28
in `out` uses PG2. The faster build in `pinned/out` uses PG1.

| Build | F27 gas / B | PG2 gas / B | PG1 gas / B |
|---|---:|---:|---:|
| e-7d graph trials before stride | 955,050 / 21,534 | 2,161,441 / 21,354 | 2,150,034 / 24,140 |
| onlylazy | 960,030 / 21,370 | 2,166,266 / 21,252 | — |
| onlylanes | 955,050 / 21,534 | 2,152,032 / 21,216 | — |
| reproduce, stride | 949,933 / 21,520 | 2,156,443 / 21,340 | — |
| mix, stride and both algebra switches | 954,913 / 21,356 | 2,146,706 / 21,099 | — |
| finalpin, stride and pin | 947,081 / 21,190 | 2,118,928 / 20,538 | 2,107,254 / 23,260 |
| all four switches | 947,805 / 21,038 | 2,110,229 / 20,381 | layout refused |

Each numeric cell is measured on a single returning call. Only the
explicitly audited configurations below carry full proof claims.
The last PG1 search could not arrange an operand 16 deep at operation
zero. These passes do not guarantee a monotone gas improvement. For
example, delaying reductions alone costs 4,980 gas on F27. At PG2 the
two algebra passes together save 8,699 gas on top of stride and pin.
The extra depth-one inlining with stride and pin alone beats that result
by another 2,975 gas.

| PG2 executed ops from `evmrun prof` | Stride + pin | All four |
|---|---:|---:|
| SHR | 20,105 | 19,623 |
| AND | 18,966 | 18,484 |
| SHL | 17,506 | 17,024 |
| OR | 10,380 | 9,898 |
| ADDMOD | 12,451 | 12,211 |
| MULMOD | 12,257 | 10,913 |
| PUSH8 | 29,927 | 29,445 |


### Execution profiles

From `pinned/out`, `measure2.sh` runs `"$V" split "$n.hex" 0 1
"in:$n.txt"`, `"$V" prof "$n.hex" "cd:$(cat "$n.txt")"`,
`"$V" stretches "$n.hex" "$(cat "$n.txt")" KECCAK256 10 100 200 300`
and `"$V" trace "$n.hex" "$(cat "$n.txt")" > "$n.trace"` under watch.
For each of F27 and PG28, `ruby hot.rb "$n" "$dir" "$dir/$n.trace"`
from `$H` with `dir=$C/out` and `dir=pinned/out` attributes instructions
to the innermost turn and charges subroutines to their caller. These
body totals are trace analysis. The five `split` categories sum to total
gas. The remaining metrics overlap them.

| Gas | F27 e-7d → pinned | PG28 e-7d → pinned |
|---|---:|---:|
| Compute | 332,711 → 329,394 | 832,125 → 791,830 |
| Needed copies | 259,565 → 256,706 | 697,306 → 656,764 |
| Other copies | 170,121 → 168,328 | 404,056 → 370,896 |
| Branches and loops | 192,437 → 192,437 | 250,804 → 250,804 |
| Calls | 216 → 216 | 81,456 → 36,960 |
| Stack shuffling | 306,928 → 304,148 | 732,264 → 730,793 |
| After KECCAK256 number 300 | 689,937 → 683,537 | 1,738,244 → 1,594,890 |
| F27 body 67 or PG28 body 103 | 99,892 → 99,892 | 370,209 → 278,817 |
| F27 body 57 or PG28 body 96 | 57,749 → 52,632 | 172,584 → 154,139 |
| F27 body 38 or PG28 body 78 | 92,304 → 92,304 | 99,297 → 93,313 |

The address-shape count in `hot.rb` rises from 1/6 to 3/6 unchecked
in F27 body 57 and from 2/5 to 4/5 in PG28 body 96. PG28 body 78
stays at 1/2. Scheduled stack work remains large. The selected PG28
still executes 19,943 SHR, 18,804 AND, 17,410 SHL, 10,284 OR, 12,451
ADDMOD and 12,257 MULMOD. F27 executes 7,685 PUSH32. Opcode counts
alone cannot identify the value pushed or prove a cancellation legal.

### Other workloads

`perl "$W" others bash more.sh` compares existing artifacts with the
small search above using swap 6, all four switches and no literal-turn
override. Each row uses `evmrun diff` on the script's fixture arguments.
For the two additional math rows, append `cap:0:1000000007 cap:1:1000000007`
or `cap:2:4000000000` to `evmrun diff "$R/examples/math/artifacts/muldiv-plain.hex"
more/muldiv-plain.hex 3 5000 aa9a0912`. These compare whole configurations
and do not isolate changes from search settings.

| Case | Calls | Old → trial B | Old → trial mean gas |
|---|---:|---:|---:|
| filter-pair | 1,064 | 503 → 503 | 19,077 → 19,077 |
| odd-totals | 1,000 | 331 → 277 | 2,987 → 3,037 |
| layer | 5,001 | 158 → 130 | 1,052 → 1,068 |
| externalLinearK | 3,002 | 2,286 → 1,166 | 20,086 → 12,885 |
| sphincs plain, known inputs | 6 | 5,459 → 5,562 | 88,520 → 89,804 |
| words | 5,000 | 96 → 99 | 233 → 242 |
| muldiv-plain | 5,000 | 147 → 147 | 359 → 355 |
| muldiv-plain, small factors | 5,000 | 147 → 147 | 147 → 155 |
| muldiv-plain, small divisor | 5,000 | 147 → 147 | 95 → 98 |

The standalone Goldilocks3 constraints graph failed branch layout
and oods failed at operation 47 of turn 7 with an operand 16 deep.
Both are search refusals. There is no gas measurement for either
trial. No tracked artifact won across its workloads, so the repository
keeps the existing artifacts. The externalLinearK result is a private
differential measurement only.

### Source, bytes and negative checks

`bash pincompare.sh` rebuilt both selected entries with the release
binary and compared `hex`, `facts`, `plan`, `low`, `rewrite`, `gas` and
`ir` to `pinned/out` using `cmp`. All matched. These rebuilds took
16.0 s at 33 / 33 MiB and 88.3 s at 54 / 54 MiB, respectively.
`bash measure.sh` ran the stride builds and `cd pinned && bash measure2.sh`
ran the pinned builds. The two invocations of `ruby pureSuite.rb`
compared status and exact return or revert bytes with the saved Solidity
revm results, using `evmrun call` for each case.

| Suite | Entry | Getter | Constructor | Unit | Exact matches |
|---|---:|---:|---:|---:|---:|
| v2 | 46 | 3 | 11 | 81 | 141/141 |
| Goldilocks3 | 60 | 57 | 13 | 161 | 291/291 |

Both runs use the e-7d companion configurations F24 and F24s (1,007,906
and 1,200,731 gas at 21,527 B) and PG26 and PG26s (2,441,981 and
2,515,645 at 20,894 B), plus the existing constructor, getter and unit
harnesses. The fixture counts cover the suites as a whole. Only F27
and PG28 have new universal entry theorems here.

For the stride and pinned directories, respectively, the following
commands replay the saved private proof sources. The measurements use
the last successful invocation per local module with independent jobs
overlapping. The watchdog writes one log per label.
Preserve the timing logs before replaying.

```sh
cd "$H"
. ./env.sh
perl "$W" CutScan "$L" --run CutScan.lean
bash laws.sh
for dir in "$H" "$H/pinned"; do
  (
    cd "$dir"
    . ./env.sh
    for key in F27 PG28; do
      for m in $(cat "$key.proofs" "$key.tests" | awk '!seen[$0]++'); do
        perl "$W" "$m" "$L" -s 65536 -o "$m.olean" "$m.lean" || exit 1
      done
    done
    perl "$W" FinalAudit "$L" -s 65536 FinalAudit.lean
    ruby audit.rb
    ruby closure.rb
  )
done
```

In both directories `perl "$W" graphHot "$L" --run ExportHot.lean`
(use label `xgraphHot` in `pinned`) exported the source graph.
`cmp` against `out/PG28.graph` passed in each directory.
Checking `HotPG.lean` took 58.2 s at 2,544 / 2,544 MiB for PG2 and
64.8 s at 2,681 / 2,681 MiB for PG1. These modules are included in the
proof sums. The pinned joint import took 1.0 s at 1,493 / 1,493 MiB.
Its separate final fixture replay took 1.3 s at 44 / 47 MiB.

The measured pinned jobs prefix labels with `x`, so `bash checkproof.sh`
in `pinned` strips that prefix into a separate log for `audit.rb`.
`CutScan.lean` finds a 56-instruction suffix cut at the two old
comparisons and at PC 16,754 in the selected PG28. This scan alone
checks only the cut. The Card proofs check the full state transition.
`bash laws.sh` separately checks the all-switch graph rewrites
`LawsF27.rewritten` and `LawsPG28.rewritten` (PG2), with only
`[propext, Quot.sound]`. Their module sums are 38.7 s at 1,766 / 1,766 MiB
and 50.4 s at 1,953 / 1,953 MiB. These prove equality of intermediate
graph outcomes and denotations.

| Configuration | Local modules | `decide +kernel` | Negative checks | Sum s | Peak process / group MiB |
|---|---:|---:|---:|---:|---:|
| F27 stride | 78 | 3,965 | 464 | 821.7 | 3,123 / 3,123 |
| F27 stride with tests | 83 | 4,171 | 670 | 827.0 | 3,123 / 3,123 |
| PG2 stride | 72 | 5,960 | 480 | 1,219.3 | 5,249 / 5,249 |
| PG2 stride with tests | 79 | 6,267 | 787 | 1,230.2 | 5,249 / 5,249 |
| F27 pinned | 78 | 3,965 | 464 | 815.2 | 3,122 / 3,122 |
| F27 pinned with tests | 83 | 4,171 | 670 | 820.5 | 3,122 / 3,122 |
| PG1 pinned | 74 | 5,758 | 480 | 1,130.2 | 5,265 / 5,265 |
| PG1 pinned with tests | 81 | 6,065 | 787 | 1,140.2 | 5,265 / 5,265 |

`audit.rb` walks imports, scans for proof bypasses, compares the
Sites and Card literals to the measured hex and hashes decoded bytes.
`closure.rb` checks local build freshness and the negative assertions.
Module sums omit extraction, failed drafts, library builds and cached
source dependencies `CfgF27` and `SrcPure`. They include embedded
negatives. The total checks include select tests that require the
original to pass and mutations to fail. The counts are examples,
including repeated checks of shared logic across builds. They do
not imply exhaustive mutation coverage.

| Runtime | SHA-256 |
|---|---|
| F27 stride | `8fff61bc90323060a8fab52a16ea210df3d69838fbd7135a37b7f60996c27aa9` |
| PG2 stride | `a9e7f26da463744b7c0ff0b3fc4e85126b66fa13f2dc1c2bd9aa76dd5b1595cf` |
| F27 pinned | `6bb14965dbc12cf6c64b13ba656971ce09fa565ee8c216ec94ac02e72bd7de66` |
| PG1 pinned | `762f6bd4577585ea412d6a6543f3f477a3f4b27ea105315fc9eb3ff63323f454` |

`FinalAudit.lean` imports both Card modules together. In each directory,
`CardF27.verified` and `CardPG28.verified` prove `Runs cd runtime
(Outcome.of (runF27 cd))` and the analogous statement for `runG28`,
for every modeled call. Both `.verified` and `.runs` print only
`[propext, Quot.sound]`. Gas, sufficient resources, deployment, the
optimizer's cost estimates, revm correctness, external implementations
of the abstract hash and precompile oracles, protocol security and
universal equivalence with Solidity remain outside those statements.

### Final repository gate

From the repository root, `bash "$D/gate.sh"` ran these commands under
watch. `$H/Heldout.mk` adds `cd e7e && ruby pureSuite.rb` in the parent
stark128 collection. That command checks the stride builds. The pinned
suite ran separately as described above.

| Command | Result | s | Peak process / group MiB |
|---|---|---:|---:|
| `make test` | 174 Rust tests passed | 15.6 | 985 / 1,071 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | passed | 274.4 | 2,821 / 6,084 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical | 915.1 | 2,206 / 3,309 |
| `MAKEFILES="$H/Heldout.mk" make heldout LEAN_NUM_THREADS=3` | passed | 45.4 | 1,728 / 3,313 |

`git diff 20394f7 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
is empty. `git grep -En '\b(axiom|sorry|native_decide)\b' HEAD --
'formal/Adder/*.lean'` found no matches.

## e-7f — Loop layouts, shared countdowns and deep operands

**Watchdog** — zero kills, zero manual stops, no 12 GB retry.
The highest process RSS was 5,231 MiB during the align PG28 proof,
the largest command group reached 8,900 MiB during `make check`,
and concurrent watched jobs peaked at 10,362 MiB. These are sampled
maxima from columns 7, 9 and 11 of `/tmp/adder-dx/e7f/runs.txt`.
The log includes a rejected operand layout, a draft Rust test compile
error, proof driver corrections and intentional generator exits.

| Entry | e-7e gas / B | e-7f proved gas / B | Gas saved | Below direct solc | Above e-7f target | EIP-170 spare B |
|---|---:|---:|---:|---:|---:|---:|
| F27 | 947,081 / 21,190 | 926,389 / 21,172 | 20,692 | 131,060 | 66,389 | 3,404 |
| PG28 | 2,107,254 / 23,260 | 2,076,677 / 22,400 | 30,577 | 196,302 | 226,677 | 2,176 |

Both builds beat the Foundry limits and the direct solc execution
baselines of 1,057,449 and 2,272,979. Both missed this stage's goals
of 860,000 and 1,850,000. The table uses reverse for F27 and both for
PG28. These are measured results for one configured successful call
each, with the same scope as e-7e.

### Loop scheduling and the checker

The production backend already counts down and tests the remaining
count at the bottom of the loop. The first opportunity was a second
subtraction for a descending index. Three new switches default to off.

* `--fuse-count 1` uses the next count for a straight turn's
  `remaining - 1` index. A single `PUSH0 NOT ADD` feeds both uses.
  The scheduler drops the old count's rename when it has no remaining
  reader. The rewrite excludes branched turns and an index exported as
  a body output. For F27 body 67 this saves 13 gas on each of 1,071
  turns. The initial version kept a useless `DUP1 POP` and measured
  931,744 gas and 21,174 B. Removing that pair saved a further 5,355 gas.
* `--align-turns 1` tries pairwise exchanges among the top three active
  slots of a leaf loop with 2–12 slots. It replays the turn and accepts
  only a lower local gas price. It preserves the opaque stack prefix and
  parked slots. Setup and exit costs can increase, and a minimum among
  these layouts may still require swaps.
* `--deep-operands 1` retries failed operand placement when spilling is
  enabled. For 1–8 operands, it targets at most `17 - arity` stack slots
  before pushes, spills non-operands and retries the ordinary reload
  path. This fixes the depth-16 refusal with depth-one frames and both
  algebra options. The proof checks the actual stores, reloads and stack
  operations.

The checker change is confined to `exactIs`. A predecessor tag for
slot k matches a subtraction node only when both inputs precede it
and denote the corresponding variable and literal one, in that order.
`exactIs_sound` uses the positive-count invariant to justify subtraction
in the word model. `Adder.FactsTest` checks a positive case and rejects
five mutations covering the wrong slot, step, argument order, opcode
and a forward reference. `#print axioms exactIs_sound` reports only
`[propext, Quot.sound]`.

### Production measurements

The baseline profiles ran first. Commands below use the private
fixture directory and scratch watchdog. `trial.sh` runs
`target/release/adder lean out/$k.graph "$dir" "$k"` with
`--shapes 0 --beam 4 --again 0 --moves 3 --places 16 --turn-jumps 1 --hot 1`
plus `--swap 2 --literal-turns 1` for F27 or `--swap 6` for PG28.
It runs `evmrun split`, `prof`, `trace` and `ruby hot.rb` for each
successful build. PG28 uses the same annotated sources and depth-one
frame plan as e-7e. The re-export of `HotPG` matched the input graph.

```sh
export R=$PWD D=/tmp/adder-dx/e7f S=$PWD/.context/heldout/stark128
export H=$S/e7f C=$S/e7e/pinned P=$S/e7e E=$S/e6e O=$S/e6d W=$D/watch.pl
export A=$R/target/release/adder V=$R/target/release/evmrun
export LEAN_NUM_THREADS=3 CHECK_JOBS=2 RERUN_JOBS=4
cd "$H"
for k in F27 PG28; do
  perl "$W" base$k bash -ec 'n=$1
    "$V" prof base/$n.hex "cd:$(cat base/$n.txt)"
    "$V" split base/$n.hex 0 1 in:base/$n.txt
    "$V" trace base/$n.hex "$(cat base/$n.txt)" >base/$n.trace
    ruby hot.rb $n base base/$n.trace' -- "$k"
done
(. ./tools.sh; build HotPG; watch graphHot "$L" --run ExportHot.lean
 cmp "$D/xgraphHot.log" out/PG28.graph)
KEYS='F27 PG28' bash trial.sh align --stride-bounds 1 --pin 1 --align-turns 1
KEYS=F27 bash trial.sh reverse --stride-bounds 1 --pin 1 --align-turns 1 --fuse-count 1
KEYS=PG28 bash trial.sh dual --stride-bounds 1 --pin 1 --lanes 1 --lazy-mod 1
KEYS=PG28 bash trial.sh room --stride-bounds 1 --pin 1 --lanes 1 --lazy-mod 1 --deep-operands 1
KEYS=PG28 bash trial.sh both --stride-bounds 1 --pin 1 --lanes 1 --lazy-mod 1 --deep-operands 1 --align-turns 1
```

| Single successful call | F27 gas / B | PG28 gas / B |
|---|---:|---:|
| e-7e baseline | 947,081 / 21,190 | 2,107,254 / 23,260 |
| align | 940,312 / 21,177 | 2,093,725 / 23,235 |
| reverse | 926,389 / 21,172 | — |
| dual | — | layout refused |
| room | — | 2,090,206 / 22,425 |
| both | — | 2,076,677 / 22,400 |

Alignment alone saved 6,769 and 13,529 gas respectively. The fused
count saved another 13,923 on F27. On PG28, the combination of operand
retry and the two algebra options saved 17,048 gas relative to e-7e.
The retry enables that build, so this measurement cannot isolate a gas
saving from spilling alone.

### Trace attribution

The tables use execution gas. The split categories sum to the direct
frame total. Stack shuffling and JUMPI counts from `prof` overlap
those categories.

| Category | F27 base | reverse | PG28 base | align | both |
|---|---:|---:|---:|---:|---:|
| Computing | 329,394 | 326,181 | 791,830 | 791,830 | 782,816 |
| Needed copies | 256,706 | 253,493 | 656,764 | 656,764 | 646,852 |
| Other copies | 168,328 | 154,062 | 370,896 | 357,367 | 359,245 |
| Branches and loops | 192,437 | 192,437 | 250,804 | 250,804 | 250,804 |
| Calls | 216 | 216 | 36,960 | 36,960 | 36,960 |
| Stack shuffling | 304,148 | 289,882 | 730,793 | 717,264 | 713,547 |
| JUMPI executions | 12,321 | 12,321 | 15,986 | 15,986 | 15,986 |

`hot.rb` assigns each PC to the innermost turn range and attributes
helper execution to its caller. Visits count executions of the turn's
entry JUMPDEST. Unchecked counts are static IR diagnostics from the
address operand of each load and store.

| Trace body | Visits per body | e-7e gas | reverse or align | PG28 both | Unchecked / total |
|---|---:|---:|---:|---:|---:|
| F27 67 | 1,071 | 99,892 | 85,969 | — | 1/1 |
| F27 34, 38 each | 298 | 92,304 | 90,516 | — | 6/6 |
| F27 60 | 247 | 76,517 | 75,035 | — | 6/6 |
| F27 41 | 356 | 61,907 | 60,851 | — | 0/0 |
| F27 56 | 307 | 53,051 | 52,151 | — | 0/0 |
| F27 57 | 119 | 52,632 | 52,632 | — | 3/6 |
| F27 54 | 136 | 35,224 | 35,224 | — | 2/3 |
| PG28 103 | 1,088 | 278,817 | 278,817 | 278,817 | 1/1 |
| PG28 96 | 119 | 154,139 | 154,139 | 137,836 | 4/5 |
| PG28 18 | 192 | 125,772 | 125,772 | 127,500 | 0/1 |
| PG28 78 | 136 | 93,313 | 93,313 | 93,313 | 1/2 |
| PG28 54, 58, 62 each | 289 | 89,901 | 88,167 | 88,167 | 6/6 |
| PG28 84 | 238 | 74,108 | 72,680 | 72,680 | 6/6 |
| PG28 75 | 323 | 61,013 | 61,013 | 61,013 | 1/2 |
| PG28 76 | 204 | 38,641 | 38,641 | 38,641 | 1/2 |
| PG28 69 | 354 | 47,188 | 44,580 | 44,580 | 0/0 |

PG28 body 103 remains the largest cost. The alternate layout saves
16,303 gas in body 96 and costs 1,728 more in body 18. Unchecked
coverage stayed fixed. For example, proving a counter below its trip
count does not establish that an offset plus that counter fits a
separately sized array. The remaining strided and offset accesses
retain their guards. This stage does not carry a byte pointer, partially
unroll dynamic loops, change the frame calling convention or defer
reverts. The unchanged branch counts show how much of the original
loop cost remains.

### Other workloads

`cd "$H" && perl "$W" comparators bash phase.sh` runs production
`adder lean` with the PG28 both settings plus `--fuse-count 1`, then
`evmrun diff` against each existing artifact on the same calls. These
are measured means against the stored artifacts, so they include the
effects of earlier optimizations as well. In particular the gain on
`externalLinearK` was already present in e-7e. All compared outcomes
agreed. The six-call sphincs sample differs from the bar workload.

| Workload | Calls | Reverts | Stored gas / B | Trial gas / B |
|---|---:|---:|---:|---:|
| filter-pair | 1,064 | 0 | 19,077 / 503 | 18,905 / 502 |
| odd-totals | 1,000 | 0 | 2,987 / 331 | 3,037 / 277 |
| layer | 5,001 | 1 | 1,052 / 158 | 1,068 / 130 |
| externalLinearK | 3,002 | 0 | 20,086 / 2,286 | 12,885 / 1,166 |
| Goldilocks3 constraintsK | 153 | 0 | 189,922 / 18,789 | 136,300 / 12,553 |
| Goldilocks3 oodsK | 53 | 51 | 409,871 / 30,092 | 297,760 / 20,450 |
| sphincs plain | 6 | 0 | 88,520 / 5,459 | 89,804 / 5,562 |
| math words | 5,000 | 0 | 233 / 96 | 242 / 99 |
| math muldiv-plain | 5,000 | 719 | 359 / 147 | 355 / 147 |
| math muldiv-plain small factors | 5,000 | 3 | 147 / 147 | 155 / 147 |
| math muldiv-plain small divisor | 5,000 | 4,998 | 95 / 147 | 98 / 147 |

The last two rows use the following commands from `$H`. These
comparisons leave the repository artifacts unchanged and carry
no new source proof claims for the trial bytes.

```sh
old="$R/examples/math/artifacts/muldiv-plain.hex"
perl "$W" smallFactors "$V" diff "$old" more/muldiv-plain.hex 3 5000 aa9a0912 cap:0:1000000007 cap:1:1000000007
perl "$W" smallDivisor "$V" diff "$old" more/muldiv-plain.hex 3 5000 aa9a0912 cap:2:4000000000
```

### Fixtures and proof replay

The private `out` directory pairs reverse F27 with align PG28.
`both/out` pairs the same F27 with the faster PG28. The selections
use the same calldata, configurations and sharing annotations. The
following commands use the retained private drivers under `$H`.

```sh
cd "$H"
bash measure2.sh
(cd room && perl "$W" suiteroom ruby pureSuite.rb)
(cd both && perl "$W" suiteboth ruby pureSuite.rb)
bash workF.sh
bash workPG.sh
(cd both && bash probe.sh && bash compose.sh &&
  (. ./tools.sh; watch TamperPG28 "$L" -s 65536 --run TamperPG28.lean PG28) &&
  bash early.sh && bash finish.sh)
bash verifyall.sh
```

`measure2.sh` runs `ruby pureSuite.rb`, then `evmrun split`, `prof`,
`stretches` and `trace`. The suite replays `cases.in` with
`evmrun call` and checks status and exact bytes against the paired
Solidity `revm.txt`. All three suite runs agreed.

| Collection | Configured entries | Getters | Constructors | Unit calls | Total |
|---|---:|---:|---:|---:|---:|
| Fr255 v2 | 46 | 3 | 11 | 81 | 141/141 |
| Goldilocks3 | 60 | 57 | 13 | 161 | 291/291 |

These totals include companion artifacts. F24, F24s, G26 and G26s
reuse the previous bytes and measured 1,007,906, 1,200,731, 2,441,981
and 2,515,645 gas respectively. Only the F27 and PG28 configurations
below are the subjects of the new end-to-end proofs.

The scripts split the generated transition, graph and rewrite
certificates into Lean modules. Private glue ties the checked
first and later turns to the existing relocation proofs. The faster
PG28 required new node numbers, spill offsets, history witnesses and
graph mutants. An initial check failed at PC 15,986 with the previous
spill layout. Updating the layout in the proof drivers let the same
packed-copy rule apply. The inspection drivers deliberately return
nonzero after printing their cuts. Neither those exits nor failed
proof drafts are counted as successful modules.

`verifyall.sh` runs `bash checkproof.sh` in both directories. It checks
the two universal `Runs` statements in `FinalAudit.lean`, then runs
`ruby audit.rb` and `ruby closure.rb`. The audit compares measured hex
with both embedded byte literals, hashes decoded bytes and counts
local imports. The closure check verifies freshness and the form of
negative assertions. Times sum successful module checks from
`$D/runs.txt`, excluding generator runs, failed attempts, cached
source dependencies and the final cross-check. Counts include shared
negative examples imported by the Card itself.

| Configuration | Modules | `decide +kernel` | Negative checks | Sum s | Process / group MiB |
|---|---:|---:|---:|---:|---:|
| F27 reverse | 78 | 3,965 | 464 | 855.9 | 3,098 / 3,098 |
| F27 reverse with tests | 83 | 4,171 | 670 | 860.9 | 3,098 / 3,098 |
| PG28 align | 74 | 5,758 | 480 | 1,148.4 | 5,231 / 5,231 |
| PG28 align with tests | 81 | 6,065 | 787 | 1,159.1 | 5,231 / 5,231 |
| PG28 both | 74 | 5,755 | 480 | 1,142.5 | 5,195 / 5,195 |
| PG28 both with tests | 81 | 6,097 | 822 | 1,153.4 | 5,195 / 5,195 |

All listed negative checks passed. These are counts of checked
examples, with shared cases across configurations. The five dedicated
counter-rule mutations are separate. For the production compiler
invocations, `reverseF27` took 14.9 s, `alignPG28` 86.2 s and
`bothPG28` 85.9 s under watch.

| Runtime | SHA-256 of decoded bytes |
|---|---|
| F27 reverse | `bd7c5e657441a141473fe296237ac53e317aca35bf233d685e27dfe2b77f61e8` |
| PG28 align | `18da8915759c7599f7cd5fc7d6de76c13f5f38ec9f689fe6d85cc265b0f30861` |
| PG28 both | `954d24d3b9c85dc80b6b52cb98d2418664740769f317cc7909e3ff4f5deb398a` |

Both joint imports passed with the current build directories first
on `LEAN_PATH`. An earlier attempt resolved an older F27 dependency
and failed on a duplicate declaration. For every modeled call,
`CardF27.verified` proves `Runs cd CardF27.runtime (Outcome.of (runF27 cd))`.
`CardPG28.verified` proves the analogous result for `runG28`.
Both `.verified` and `.runs` print only `[propext, Quot.sound]`.
The proofs cover source outcomes and exact runtime bytes. They leave
gas, sufficient resources, deployment, implementations of abstract
hash and precompile oracles, revm correctness, protocol security and
universal agreement with Solidity outside their scope.

### Final repository gate

From the repository root, `bash "$D/gate.sh"` wrapped each of these
commands in `perl "$W"` with labels endTest, endCheck, endRerun and
endHeld. The held-out makefile supplies `cd e7f && ruby pureSuite.rb`
for the stark128 parent directory. The faster PG28 suite ran separately.

| Watched command | Result | Seconds | Process / group MiB |
|---|---|---:|---:|
| `make test` | 176 Rust tests passed | 19.2 | 947 / 1,578 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | passed | 653.1 | 3,031 / 8,900 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` | byte-identical | 903.2 | 2,090 / 3,363 |
| `MAKEFILES="$H/Heldout.mk" make heldout LEAN_NUM_THREADS=3` | passed | 182.1 | 3,023 / 4,925 |

`git diff --numstat 31040f2 HEAD -- formal/Adder/{Lang,Plain,Evm,Check}.lean`
shows only Check.lean, +8/−0. The proof is in Sound.lean. The dedicated
checks ran under `cd formal && perl "$W" predTest lake build Adder.FactsTest`
and again in the gate. `git grep -En '\b(axiom|sorry|native_decide)\b' HEAD --
'formal/Adder/*.lean'` found no matches.
