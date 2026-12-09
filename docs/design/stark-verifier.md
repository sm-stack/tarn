# The Circle STARK verifier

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
