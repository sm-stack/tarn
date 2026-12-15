# The two layers of the check and the certificate

The kernel of words and the facts that it computes the source, the copy
the optimizer lowers and what its certificate says, a second graph given
as a hint, and numbers added at once.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## The two layers

- The check has two layers. The optimizer hands over the
  kernel of words its code was laid out from (`<name>.ir`: `word`, `num`,
  `op` and `ite` nodes, and for a loop `wvar`, `wloop` and `pick`), the
  lower check proves the code computes it exactly, and
  the upper check (`Refine.lean`) proves it computes the source: a numbered
  list of facts (`<name>.facts`), each a node of the kernel of words, a tag
  over the source's nodes and the earlier facts it rests on, each passing
  one local rule (`ruleOk`). The facts are checked in pieces of 400
  (`Covered`, `covered_of`); `refine_outs` joins the two layers, and
  `refine_outcome` does for a kernel that requires. A loop of the kernel of
  words carries its state as words: `wvar` and `wloop` are `var` and `loop`
  without the `% P`, in `Lang.lean` for this and not written by `Build`.
  The certificate gives a bound for each component (`Frame`); a body's facts
  start from "congruent to the source's, within the bound" and `bodyOk`
  says the next state is there again, so `turns_rel` covers every count and
  `loops_rel` hands that to the rule for a `wloop`. The lower check knows
  no field arithmetic: `tagIs`, `okPair` and what else reads a word as a
  field element live in `Refine.lean`. `Gen`'s modes are `artifact`,
  `structured` and `contract`, with the witness or plan in the kernel of
  words' numbering (`<name>.wit`, `<name>.plan`); `tamper` corrupts the
  code and `tamper-facts` the facts. Each
  loop has a body of its own in the kernel of words, lowered for the bounds
  it starts from, and its certificate names the source's body it stands
  for (`Frame.invs`, `BodiesRel`). An entry of the certificate is a fact
  about one source node or a sum of them (`Entry`); the entries about the
  outputs and the requirements are named (`O` and `Q` lines), since a node
  may have several.

## The source's nodes, the shared copy and sums

- A graph read from Lean is kept node for node: the certificate names its
  nodes. The optimizer lowers a copy with equal nodes shared and constants
  folded (`FGraph::shared`) and, where that changed anything, the kernel as
  written too, and keeps the cheaper by gas over `--runs` calls plus 200 a
  byte: a value shared across the sides of a branch has to stay on the
  stack, which may cost more than computing it twice or not fit at all (the
  sponge). `--share 0` lowers only the kernel as written. `words.rs` writes
  what each node of the result is in the source. A node of the kernel of
  words may stand for several source nodes, with an entry for each. Where
  the copy folded a node away, the entry is a sum (`Lin`): a `Form` of
  source nodes with coefficients, from the sums of what the instruction
  takes (ADD, ADDMOD, MOD, MULMOD by a constant, p minus) or from another
  entry about the same word, plus equations of the source (`Eqn`: a node's
  definition, a constant computed from constants, a product with one) that
  rewrite the sum without changing it. `convOk` reads a sum that is one
  node as that node. The generator computes each sum with the checker
  (`fillSums`), so the optimizer names only premises and equations.
  Regrouping sums and multiplying by constants are in the rules; the
  optimizer does neither by itself, and reaches both through a second
  graph of the function (next).

## A second graph as a hint

- A kernel that is field arithmetic in a straight line may be given a
  second graph of the same function, computed another way: `adder lean
  ... --hint <graph>`. The graph is a hint, written by anyone and trusted
  for nothing: the theorem states the function as written. `adder`
  builds from it as from any graph (the Rust check compares that code
  with the hint) and `hint.rs` writes the certificate that its words are
  the source's. Every value, of the source and of the kernel of words,
  is a sum of atoms modulo the modulus, an atom being a calldata word or
  a product of two values that are no numbers. A product of the kernel
  of words must be an atom of the source, the product of the same two
  sums: its entry is the rule for a product, with its operands said to
  be the source's own. Every other word is a sum of source nodes (`Lin`)
  by its instruction. Where that sum has more terms than need be it is
  written again: as one source node and a number, or over the nodes the
  source computed since the last product the word depends on and before
  the next (a stretch), by solving for their coefficients. The nodes
  read past the stretch are tried first, since the source goes on from
  them: with the latest first a partial sum was taken, each entry
  unfolded two rounds of the source, and T3 had 7,615 equations for
  2,389. The equations are the source's definitions, unfolded from the
  latest node of the difference down. No rule of `Refine.lean` was
  added: the entries are `Lin`, `convOk` and the rules for instructions.
  Where no certificate is found the kernel's own build stands and the
  report says why; the hint's build is kept only where it is cheaper
  over `--runs` calls plus 200 a byte. Nothing in `src/` knows a matrix
  or a round: `examples/poseidon`'s crate writes the hint (`poseidon-rs
  sparse`, for any number of lanes: the lanes a partial round does not
  raise are kept as `y` with `x[1..] = B y[1..] + o`, a round is then
  `2t - 1` products with a number for `t * t`, `B` is applied once after
  the last partial round and `o` goes into the constants of the round
  that follows). Measured: T3 16,333 gas and 10,722 B to 11,922 and
  13,287 B (the library as deployed 18,049 and 23,478 B), T4 27,670 and
  16,328 B to 16,021 and 18,427 B (34,478 and 14,189 B); 1,432 and 1,918
  entries, sums of at most 3 and 4 terms, 2,389 and 5,817 equations. A
  build with a hint lays out the hint's copies too: T3 103 s to 142 s,
  T4 347 s to 659 s, with the binary before and after run one after the
  other. T4 was measured while its artifact was kept; `examples/poseidon`
  now holds T3 alone, and the crate reads that library only. Out of
  reach: a product the source does not compute, as
  Karatsuba's are (the source has no node for one); a product with a
  number left unreduced (a `wmul` by a number has no `Lin` rule, so such
  a build is refused); anything but field arithmetic in a straight line.
  A sum is of a fixed size only while each stretch of the source spans
  what the words hold there. A word that is no sum of a stretch's nodes,
  because the source combines there what the hint keeps apart or
  computes nothing more from a value the hint still holds, is said over
  older nodes and gains a term at each product it takes in; neither
  hash has one. `tamper-facts` has a number that a sum is multiplied by,
  one more, as a code built from a hint with a constant changed holds
  it: the entry about it as it was is refused, and with the entry made
  to say the new number, the sum that rests on it. From such a hint
  `hint.rs` writes no certificate (T3 with one constant of the hint one
  more: "a product the source does not compute", and the kernel's own
  build is kept).

## A hint for a function's body

Built on 2026-12-07 for a held-out function (A in `testing.md`: the path
of a Merkle tree whose hash is the example's T3, a function of the
kernel called once a level).

- What stood in the way, three things in `src/` and none in Lean.
  `main.rs` read `--hint` only where the kernel is field arithmetic in
  a straight line: a kernel that loops or calls went another way and
  the flag was not looked at. `hint.rs` knew one leaf, a calldata
  word: a function's argument (`WV`, which the source holds as a word
  read as a field element, or as a residue within a bound) had no
  atom, and a body's results (`N`) were no outputs. `words.rs` wrote a
  body's entries only from where each source node went in the copy,
  and no node of the source goes anywhere in a second graph.
- `Refine.lean` is as it was. An entry that is a sum (`linAt`) is
  checked whatever the frame, a body's as a kernel's: an argument has
  the entry every body's has (`.wvar`, with the frame's bound, or as
  the word it is), `premForm` reads it as a sum of one node, and
  `fnOk` asks of the results what it asks of any function's. One
  equation that no certificate had used is used: an argument read as
  a field element at two nodes of the source is one word, and the two
  readings meet at it (`defn` of an `ofWord`, which `eqForm` had).
- How it is taken. The graph is of one function: as many calldata
  words as the function has arguments, in their order, and as many
  outputs as it has results. Each function of the kernel that is field
  arithmetic in a straight line of that many is tried: for each copy
  of the kernel that is not of sums at once, one more copy with that
  body as the graph computes it (`Kernel::hint`, `Shared::with_hint`),
  lowered and laid out as any, its body's certificate from `hint.rs`
  (`certify_body`). Where none is found the copy is not used and the
  report says why. Such a copy is one more way to lay out a copy that
  came before it: taken like sums at once, where it is cheaper over
  `--runs` calls plus 200 a byte and no way through the code is
  dearer. Taken as any copy is, by price alone, A's was the copy as
  written, 3 gas cheaper a level, with its two reverts before the
  loop 6 and 3 dearer than the code without a hint.
- No rule of the checker is new, so no mutant is: the cases a body of
  sums gives rise to are `tamper-facts`'s as they were (15 for the
  test below, a number that a sum is multiplied by among them).
- A, from its source as it is, `adder lean out/verify.graph ... --hint
  <examples/poseidon>/out/t3-sparse.graph`: a level 16,550 to 12,161
  (the certificate: 1,433 entries, 787 of them sums of at most 3
  terms, 2,389 equations), 11,041 B to 13,613 B. The figures by path
  are in `testing.md`. The build 99.8 s without the hint (the binary
  before; this one without the flag 99.5 s and the same bytes) and
  157.9 s with it, two more copies laid out; the proof file 43.5 s
  and 2.41 GB to 42.2 s and 3.00 GB, each read alone.
  `examples/poseidon`'s T3, which takes the flag as before, is the
  same bytes, facts and witness.
- The test is `blendTwice` of `tests/control`: a function that applies
  two matrices one after the other and squares, called twice, and for
  its hint the graph of `blendHint`, their product applied once. 140
  B and 363 gas in the model without the flag, 116 B and 212 with it
  (Solidity's 156 B: 510 a call for 212, `evmrun diff`, 5,000 calls
  of any words and 5,000 of small ones). Its body reads each argument
  at two nodes, which is what found the equation above.
- Not done. A function with a loop, a branch or a call of its own has
  no hint: the certificate is of field arithmetic in a straight line.
  A residue argument (`var`) read at two nodes of the source has no
  equation that joins them and such a hint is refused; no kernel here
  has one, and that kind of argument is taken by `hint.rs`'s unit
  test alone, not by an artifact. One graph is one function's: two
  functions with a hint each would need the flag twice. A loop's
  body, which is no function, has none.

## A source constant not below the modulus

- The source's constant need not be below the modulus: `den` reduces
  it. The optimizer writes the residue, and the kernel of words holds
  that. `tagIs` took a literal for a constant of the source only where
  the two were the same number, so a fact of an operation on such a
  constant was refused and `Gen` stopped at "the upper check refuses a
  fact": the code was right and could not be proved. `tagIs` now asks
  that the two have the same residue (`k' % μ == k % μ`), which is all
  `tagIs_sound` used of the equality. `Refine.lean` is not among what
  is read; the rule is wider by this and its proof is the old one with
  a `% μ` on each side.
- Found by a held-out function (C in `testing.md`: a hash whose 220
  constants are digests as they come, 169 of them not below the
  modulus). The case kept is `tests/straight`'s `mix`: the last row of
  its matrix is written with the modulus added to each constant. Its
  code and its facts are the same bytes as before, the graph is not,
  and `Gen` refused it until the rule changed. `tamper-facts` has an
  operation on a constant of the source with the entry about that
  constant made to say one more, refused: the wider rule still holds a
  literal to its constant. It prefers a constant not below the modulus
  and takes any where there is none, so every artifact of field
  arithmetic on constants has the case.
- C built again from the constants as its generator pushes them: the
  code, the facts and the witness are the same bytes as from the
  constants reduced by hand, and the proof file differs in one line,
  the source's graph. Read alone, 47.7 s and 2.77 GB; the one of the
  reduced constants, 48.0 s and 2.78 GB (`lake env lean` on each,
  after the other).

## Numbers added at once

- Numbers added to a word one after another may be added at once: `(p +
  a) + b` is `p + (a + b)`, and the same where a step is a SUB of a
  number (`FGraph::at_once`, `one_step`). The copy's node is the node the
  steps start from and one number, added, or taken where that is the
  shorter to push. A turn of a loop taken several turns at a time then
  reads calldata at offsets from one pointer and moves the pointer once.
  The number stands for no source node. The upper check has one rule for
  it, an alternative of the rule for an instruction on words (`foldOk`,
  in `Refine.lean`). Every fact about a word is still an `is` fact: no
  entry says a word differs from a source node by a number. The rule
  reads the source's own steps down to where they start (`peel`: a node
  as a node and a number, as words, by its ADDs of a number and its SUBs
  of one), asks that the word be exactly that node and that the number
  be what the steps come to (for a SUB, what makes 2^256 or 0 with it),
  and `peel_sound` and `foldOk_sound` say the instruction leaves the
  source node's word. The lower check needed nothing: ADD and SUB are
  word instructions. `tamper-facts` has what only this rule refuses:
  such a fact said to be about the source's node a step before. The
  copies with sums at once are two more ways to lay out the copy that
  was kept, shared or as written: in its bodies alone, and in the
  kernel's own nodes too (`AtOnce`, `Kernel::of`). One is taken, like
  swaps to any depth, only where it is cheaper and no way through is
  dearer, and the build's report says where a cheaper one that is not
  taken is dearer; `--fold 0` leaves them out. Measured, a turn of four
  in the model (the build's report now gives a turn of each loop): the
  array sum 110 gas to 93, which is what the same turn written by hand
  costs; a Merkle path 424 to 406 and by the leaf's index 448 to 436; the
  eight levels of `climb8` (`tests/hash`), written out, 1,470 to 1,459 in
  all.
  Not taken: Horner's rule, 216 for 214, where a step waits for the
  modulus and `x` to be copied and not for the pointer, and the tree
  loop of `tests/hash`, 822 for 813 (with the path's pointer
  alone 812, with the level's alone 834), whose stack has no room for
  two words that stay through a turn. In the
  kernel's own nodes the same costs a swap as often as not: there it
  made a revert of `sumChecked` 3 gas dearer (119 for 116), which is why
  the bodies are tried alone first. Not done: a number multiplied,
  shifted or masked in steps, which is `peel` with another instruction;
  a shift and a mask read as one of each (`x` shifted by a number either
  way and masked is closed under SHL, SHR and AND with numbers), which
  took a level of the leanSPHINCS tree as a piece from 174 gas to 171
  with the source written so (measured then, beside solc's 165). That
  account said 3 of the 9 gas were this and the other 6 a word that is
  0 or a power of two taken as the bit that chooses a place. Measured
  on the whole verifier on 2026-12-06 it does not hold for a layer's
  level: there the arithmetic is 3 gas less than the verifier's and
  the whole difference is SWAPs and POPs; the 6 are a FORS level's
  (`layout.md`, a level of a tree beside the verifier's own code).

## A loop's state in the upper check

- In the upper check a component of a loop's state has a bound, or 2^256,
  which no word reaches, for one kept as a word (`CompRel`): there the
  kernel of words and the source have the same word, and the facts about
  it are `is` facts. The turns left are a word both sides agree on. A
  `Build` kernel marks its words by where it puts them (`loopOf n init
  winit`: residues, then words; `Turn.left` is the turns left).

## The meaning the two layers are proved about, 2026-12-09

- Both layers are proved about `Kernel.lean`'s language and no longer
  about `Lang.lean`'s. `Kernel.lean` has `Lang.lean`'s nodes and, beside
  them, a value that is an array, a loop that stops or fails, a function
  that fails, a requirement in a body and a hash of parts placed at run
  time. It is not trusted: `Lang.lean` did not change, a kernel written
  with `Build` or read by the reader is still an `Adder.Compiled`, and
  every final theorem is still stated in `Lang.lean`'s words. The reason
  and the alternatives are in `../archive/stark-verifier.md`.
- The checker's files (`Check`, `Sound`, `Loop`, `Frame`, `Call`,
  `Dispatch`, `Refine`) are in `namespace Adder.Kernel`, so `Node`, `den`,
  `Loops` and the rest are that file's; `Modulus` and what the reader's
  files use stay in `Adder`. `Gen` sends the source kernel there by
  `upNode`, `upBody` and `upReqs` (`Bridge.lean`), the artifact proves
  the code against that, and its last step rewrites with `den_src` or
  `outcome_src`, which say that a kernel sent there has the node values
  and the outcome it has in `Lang.lean`. The bridge stays: it is how a
  `Build` kernel's theorem is in the words its reader reads. Since
  2026-12-10 a kernel read from a function does not go through it:
  the reader writes `Kernel.lean`'s nodes (`control-flow.md`, step a).
- **What the checker takes is what it took.** The proofs speak of words:
  `L.wturned` and `L.wcalled` are a loop's end and a function's results
  as words, a body is `Body.plain nodes next` (no array, no requirement,
  no stop), and `wturns`, `wapplied` are what such a body computes
  (`KernelProps.lean`, where `loopsBelow_at` says the general loop of a
  plain body is `wturns`). A node that only `Kernel.lean` has is refused
  by having no rule: the step functions of `Check.lean` match the
  instructions' nodes and fall to `none` on any other; the loop's entry,
  the call and the upper check's rules match `.loop b c init [] (.word
  j)`, `.call f args [] (.word j)` and their `.res` forms and are `false`
  on any other shape; and every statement about a body asks
  `bodyAt … = some (.plain nodes next)`, which a generated file proves
  by `decide` and cannot for a body that stops, asks or holds an array.
  A kernel's requirements reach the theorems only as `upReqs` of pairs,
  so there is no `ran`. Soundness is closed by this and not by a
  hypothesis: each rule theorem is proved for every list of nodes, and
  says nothing where its check is false.
- Not weakened: no Boolean check lost a conjunct. The patterns for a
  loop and a call gained `[]` for the arrays and `.word` or `.res` for
  what is taken, the span of a call's region is written with an
  environment of words and no arrays, and nothing else in a check
  changed (`git diff a3b6058 -- formal/Adder/Check.lean` is the
  namespace, an import, the coercion of `Loops` onto `wturned` and one
  qualified name). The 95 tamper files were generated again
  and are the same lines but for their `open`, and all are refused.
- What 1b cost in the library: 209 lines added and 196 removed over the
  seven files, 90 and 54 in `Gen.lean`, and `KernelProps.lean` (463
  lines). 800 to 1,300 was estimated for the seven files: the proofs
  rested on `den_add` and its like and on `loopsBelow_at`, which were in
  `Lang.lean` and have the same statements over the new meaning, so
  most of `Sound.lean` went through on a change of namespace.
