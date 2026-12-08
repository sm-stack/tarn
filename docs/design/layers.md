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
