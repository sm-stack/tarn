# CLAUDE.md

Guidance for AI coding agents working in this repository.

## Project Overview

An optimizing compiler for what a Solidity `pure` function may compute, plus
precompile calls. The function is written in Lean; the compiler returns EVM
bytecode and a Lean theorem that the bytecode computes the Lean source.

Decisions already made; do not reopen them without being asked:

- The source language is Lean. We do not optimize existing Solidity or solc
  bytecode.
- The optimizer (Rust) is untrusted. A checker written in Lean is proved sound
  once, and every artifact is checked with `decide +kernel`. We do not prove
  the compiler.
- The default output is a contract of its own, deployed once and called from
  Solidity through an `interface` or an external `library` function. The
  theorem then covers every deployed byte and solc is not involved.
- Inlining into a Solidity contract through Yul `verbatim` is the opt-in
  form, for functions too small to pay for a call (measured on Poseidon2
  `hash2`: about 430 gas per warm call, about 2,900 on the first call of a
  transaction).

- The verifier the language grows toward is the leanSPHINCS verifier
  (`LeanSphincsLayeredAsm.sol` of partylikeits1983/leanSPHINCS, MIT; the
  scheme is EthLib's, PR #152): one pure function with a Lean
  specification, whose authors list as not proved what the checker here
  proves of a code, where each value lies in memory and which bytes each
  hash takes. The specification is EthLib's at commit `cad48a9`, the last
  with the verifier's bytes, where the hash is a parameter
  (`verifyWith H`): `examples/sphincs/spec` keeps its 18 modules
  unchanged, a package of its own with no dependency, which builds on
  Lean 4.33. That specification is no longer kept upstream: EthLib changed
  the layout to FIPS 205's and then removed the module, the version that
  lives is leanVM's, in that layout, and no EVM verifier follows it. So
  this verifier is the benchmark problem, taken for the features it draws
  out of the language. The whole verifier is one function here, proved
  to be what its bytecode does (`examples/sphincs`); that the function is
  that definition is not yet begun. StarkWare's verifier for Cairo is set aside after one
  periodic column (`examples/starknet`); leanVM's WHIR verifier and the
  SNARK verifiers are not targets.

- The EVM model is our own, in Lean core. Proving it agrees with an existing
  Lean model is later work, in a separate package.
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
- A kernel is total: every node has a value. `require` lists nodes that must
  be nonzero, each with the data to revert with, and `outcomeOf` says the
  call reverts with the data of the first that is zero and returns the
  outputs if none is. So requirements are tested in their order; where in
  the code is the optimizer's choice. The checker follows the JUMPI on a
  requirement like any branch: the failing side must reach a REVERT with
  that data, on a path where the earlier ones hold (`revert_sound`,
  `FailsAt`), and the last piece needs the fact from every requirement
  (`last_held`).
- A contract of several functions is a list of kernels with selectors.
  `dispatch` is its meaning: the function the call's selector names, or a
  revert. The dispatcher is checked like any code against a node list of
  its own (`Gen.dispatchNodes`), and each function as a kernel from its
  entry, where the stack is empty (`empty_transfer`). In the graph text an
  `X <selector>` line starts each function.
- A loop body reads a table of constants with `pick`: the entry at the turns
  left, within a mask. The mask makes the node total and the read safe with
  no bound on the count. The table is data after the code, copied into
  memory before the loop; the checker follows AND, SHL, ADD and MLOAD on
  the counter (`cslot`) and compares memory with the whole table. Memory
  that holds only literals passes through the loop rules (`memOk_lits`).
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
- `ite` and `loop` are compiled and proved automatically: the optimizer lays
  out the branch or the loop and writes a plan of its pieces, and `Gen`
  follows the plan with the checker to write every state and the proof that
  joins them (`tests/control`).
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
  is 3 of the 9 gas a level of the leanSPHINCS tree still costs beside
  solc's (174 for 165; 171 with the source written so, measured); the
  other 6 want the lower check to take a word that is 0 or a power of
  two for the bit that chooses a place.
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
- The model's memory is bytes, a byte at each offset and zero where
  nothing was written (`Machine.mem`, in `Evm.lean`): MLOAD reads 32 of
  them as a word (`loadWord`), MSTORE writes a word's 32 (`storeWord`),
  CODECOPY the code's (`copyCode`), at any offset. RETURN gives whole
  words and fails on a length that is not a multiple of 32; REVERT gives
  bytes. MSTORE8 writes a word's low byte (`storeByte`) and CALLDATACOPY
  bytes of the call's data (`copyData`). What the model does at places
  and lengths that are no multiples of 32 is run beside revm on codes
  assembled by hand (`examples/sphincs/model`, in `make check`): a new
  way through memory in `Evm.lean` gets a case there.
- The checker follows memory as the writes made, the latest first
  (`Seg`, in `Check.lean`): from a place on lie `len` bytes of a tagged
  word, from its byte `start` on. A read finds the latest write that
  reaches its bytes (`byteTag`, and `wordTag` for a whole word), so a
  word stored over part of another hides that part and leaves the rest:
  nothing is cut, and a store only adds a write. A place is a literal
  offset; or one of the two offsets a bit chooses (`Place.when`), a
  write at an offset that is a node being remembered as two, one for
  each value of the bit; or a number past a parameter that is an address
  (`Place.past`), where a function writes what it was told to write
  there; or a write that was made and is no longer known
  (`Place.gone`), which a call leaves over each stretch the function
  called may write: nothing is found where it reaches, and it hides the
  older writes there.
  A read is told a bit's value, a parameter's, or nothing (`Given`,
  `Place.reach`): told nothing of the bit, a write a bit places hides
  what it may reach, and is found nowhere; told nothing of the
  parameter, a write past it lies somewhere at or above the parameter's
  lower bound (`Reach.above`), so a read below that bound passes it and
  one above finds nothing; told the parameter, it lies at that offset. A
  store takes only a tag whose bound is below 2^256, since 32 bytes of
  the word are written.
- Tagged memory promises only what a read finds (`MemOk`, with `Holds`
  and `AsmOk`, in `Sound.lean`): the word found at an offset is what its
  tag says, and the byte found at an offset is that byte of a word its
  tag says, read with no bit's value given and with any that is the
  bit's. Bytes no read finds are forgotten, and no instruction the
  checker passes reads them. So a state may drop writes (`memSub`,
  `memOk_sub`: what the smaller list finds, the larger finds the same,
  and the smaller has only literal places), and a loop's head does: it
  keeps the literal words still read as written, a table, and the bytes
  no turn writes over of a word that is a component of the state no turn
  changes (`memKept`: each write says the same a turn later; at the
  entry the write is read as the body's node for the component,
  `entryKeeps` with `retagOk` and `memOk_retag`), and forgets what else a
  turn or the code before the loop wrote. A turn may therefore write
  memory of its own. The join of a branch drops writes the same
  way where its sides wrote differently (`chooseOk`); the generator keeps
  what both sides find the same, byte by byte, at literal offsets
  (`commonWrites`). `tamper-calls` has a join said to remember a write
  only one side made.
- The rules on bytes of memory are one function (`cbytes`, with
  `cbytes_next`). MSTORE at an offset a bit chooses, MSTORE8 and
  CALLDATACOPY of at most 32 bytes add a write at the place or the two
  places `placesOf` gives: for an offset that is exactly a node, the
  witness names a bit node (`isBit`) and the node must come to a number
  for each of the bit's values, by instructions on the bit and numbers
  alone (`evalAt`). A copy's bytes are the first of a calldata word: at
  a literal offset that word, at a node's the `read` the witness names
  (`dataTag`). KECCAK256 of a `hash` node the witness names is checked
  byte by byte: each byte of the stretch must be the byte the node's
  cuts name of a word that is exactly the node's argument
  (`checkParts`). The witness then names the node again, or a bit: with
  a bit the check is made once for each of its values, each write the
  bit places lying at its place for that value and each argument that is
  an `ite` on the bit read as its arm (`armOf`, `hashOk`). So a word
  stored at the place a bit gives it and a copy at the other are two
  parts in the order the bit says, with no branch and no rule of their
  own; `cstore` and the hash of whole words (`ccall`) stay as they were,
  on the same memory. `Gen.byteMutants` writes what only these rules
  refuse: a copy of half its bytes, which leaves in the hash half of the
  word stored there before; a byte or a hash one place off; a word that
  is no bit in the bit's place, and a place said to rest on one; a hash
  a bit places checked as if none did.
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
- A kernel may also be an ordinary Lean function of numbers, next to
  `Build`, which stays. The function is written with the arithmetic of
  `Plain.lean` (`wadd a b := (a + b) % 2 ^ 256`, `fmul a b := (a * b) % P`:
  what each operation is, with nothing of the kernel language), `let`, and
  whatever Lean can work out as the function is read: other functions,
  pairs and structures of numbers and `match` on them, lists of constants
  and `List.foldl` over them. It returns a number, a list of numbers, or an
  `Outcome` where it may revert: `.require c data <| rest` asks, and
  `.returns` ends (`Outcome.require` in `Plain.lean`). `plain_kernel f`
  (`Read.lean`) follows the function as Lean would evaluate it, the numbers
  it does not know standing for themselves, and writes a body (`Prog`):
  each number that gets a name as one binding, each requirement where it
  is asked, then what is returned. It declares `f.kernel` with
  `f.denote : denote f.kernel cd = f (cd 4) (cd 36) …`, or `f.outcome`
  about `outcome`, so the final theorem states the function. `Expr.lean`
  proves once that the nodes compute the body (`denote_plain`,
  `outcome_plain`), and that each operation of `Plain.lean` is the
  instruction of `Lang.lean` (`bin_eval`). A body is first-order: a
  variable is the number of its binding, and what the variables are sits
  in a trie (`Trie.put`). That shape was measured: with variables bound by
  Lean functions the proof that an expression uses them as given grew with
  the square of the body, and with a list for the variables so did reading
  one bound long ago. The reader refuses what depends on a number not
  known as it reads (a `match` or a recursion on one), and a number of
  2^256 or more, which `wsub` and `wnot` would not treat as the EVM does;
  `ReadTest.lean` holds a case of each.
- A loop of such a function is `iterate n init step` (`Plain.lean`): `step`
  applied `n` times, each told how many are left, the first `n` and the
  last 1, as `turns` counts. `n` is any word not known as the function is
  read; on one that is known `iterate` is written out like any recursion.
  The state is a number or an ordinary tuple of numbers, and `entryAt
  table r` is a table's entry for the turns left: `table[r - 1]`, the
  `pick` node `Build` writes. In `Expr.lean` a loop of a body means the
  same `iterate`, on the tuple type `Tup k` that unfolds to the
  function's, so `f.link` stays `rfl`; no user writes `Tup`. The state is
  a tuple of expressions there (`denTup`, `Prog.tupOf`) and not a
  component taken out of a list of values: where the kernel compares the
  two sides it then unfolds an expression's meaning first, where from a
  lookup it unfolded the function's arithmetic first, 2^256 steps of a
  `wsub`. `turns_ok` joins `iterate` to the kernel's `turns`: where one
  turn of the body's nodes is one step, every count is, by induction.
  The kernel keeps each component of the state as a residue or as the
  word it is (`Prog.loop`'s `ws`; `var` and `loop`, or `wvar` and `wloop`).
  A word asks nothing. A residue is kept only where the component starts
  from a node of field arithmetic and each turn leaves one, which the
  reader decides and a check Lean's kernel computes confirms
  (`Prog.checked`: `residues`, and `readsB` for where a `loop` node starts
  from); a turn that leaves another component as it is leaves what that
  one is. What the step reads from outside the loop the kernel carries in
  its state: as a residue where the step gives it to `fadd`, `fmul`,
  `fneg` or `felt` alone (`cr`, `strict`), and as the word it is anywhere
  else (`cw`). The turns left are a word (`E.turns`). Still refused: a
  loop written directly in a loop's body (it goes in a function the body
  calls), a requirement there, a state that is a list, and
  a table read by anything but the turns left. A table can be read from
  the front only as `entryAt table.reverse r`, which is the table's last
  `n` entries in order. `entryAt_of_le` (`PlainProps.lean`) says it is
  `table[r - 1]` while `r` is at most the table's length. What a body
  reads from outside as a residue is read through `ofWord` where it starts
  the loop: no instruction, though measured once at two `SWAP1`s before
  the loop (6 gas, 2 B) with two such values, and at nothing with one.
- A loop of an ordinary function may be taken several turns at a time.
  `plain_kernel f unrolled 4 8` (`Read.lean`) declares, beside `f`'s
  kernel, `f.by4` and `f.by8`: the function with `iterateBy e` in the
  place of `iterate` at each loop whose step does not read the turns
  left, in `f` and in what it names (`unroll`), read as any function is.
  `iterateBy e n init step` (`PlainProps.lean`) is `2 ^ e` steps a turn
  for `n >> e` turns and then the `n & (2 ^ e - 1)` that remain, a turn
  each; `iterateBy_eq` says it is `iterate`, whatever the count, and
  `f.by4.same : @f.by4 = @f` follows by rewriting. So `f.by4.denote`
  states `f` as written, of another kernel: two loops, the first with a
  body four times as long. Nothing below the reader changed: the lower
  and the upper check see a kernel with two loops. A loop whose step
  reads the turns left, a table's entry among them, stays as it is,
  since each of its turns is told another number, and so does a loop
  written with `Build`, which has no reader: such a kernel is written
  with the longer body by hand. `adder lean <graph> ... --as by1 --form
  by4=<graph> --turns N` lays out every form and keeps the cheapest by
  gas at `N` turns of each loop over `--runs` calls plus 200 a byte
  (`Structured::gas_at`: the mean over the sixteen counts from `N - 8`
  on, the same counts for every form, a loop whose count is the number
  shifted right taking it shifted and one under a mask the number
  masked; pricing a form of two loops at `N >> e` turns and half the
  mask beside `N` turns as written compared 17.5 steps with 16); a form
  other than the first is no candidate where its search does more than
  `FORM_WORK`; `<name>.form` says
  which, and the artifact's `function` states the function whichever it
  was. Without `--turns` a loop is priced at one turn, as every other
  choice here is, and nothing is unrolled: the turns expected are the
  example's to say: 16 for the arrays of `examples/calldata`, for the
  Merkle paths and for the tree loop of
  `tests/hash`, all kept four turns at a time. Measured, gas at
  0, 1, 3, 4, 16 and 32 turns: the array sum 70, 118, 214, 262, 838,
  1,606 as written and 133, 181, 277, 226, 505, 877 by four (73 B and
  159 B); a Merkle path 89, 213, 455, 576, 2,028, 3,964 and 146,
  270, 512, 555, 1,773, 3,397 (96 B and 247 B; Solady's 318, 478, 726,
  850, 2,338, 4,322); the tree loop 133, 357, 799, 1,020, 3,672, 7,208
  and 227, 457, 911, 1,043, 3,482, 6,734 (175 B and 519 B). A call of
  fewer turns than are taken at a time pays for the second loop's
  entry, 57 to 112 gas. A turn that is several turns has a long body,
  and each layout tried for a loop is a build of the whole kernel: a
  loop's layouts are tried all together where there are at most 2,000
  and they times the work of one build (`WORK`) are at most
  `ALL_LAYOUTS`, one at a time up to `ONE_BY_ONE`, and past that the
  state stays in its order (the tree loop by four, whose body is 130
  operations: 519 B and 1,273 gas a turn of four, where the search one
  at a time gave 515 B and 1,262 in four minutes). Where the state a
  loop starts from is out of reach of the moves allowed in a kernel of
  several loops, as after another loop, the search for it goes as deep
  as a call's.
  `--period k` makes a turn of a straight-line kernel's loop build `k`
  of the repetitions found: the permutation's, 3,894 B and 17,432 gas,
  is 3,949 B and 16,202 with two rounds a turn and 4,051 B and 15,250
  with four (not adopted; the permutation's artifacts are no longer
  kept, and the loop of a fixed number of turns is `sixteen-loop` of
  `tests/straight`).
- A call brings its data, the length of that data and a value (`Call`, in
  `Lang.lean`). The data is bytes, a byte at each offset, and `cd o` is
  the word its 32 bytes from offset `o` make, big end first (`Call.word`,
  with `bytesAt` and `loadWord`), so that a word of the data is below
  2^256 by `Call.word_lt` and no theorem asks it of the call. A kernel reads a
  calldata word at an offset that is a node (`read`), the length (`size`)
  and the value (`value`); `Evm.lean` has CALLDATASIZE and CALLVALUE, each
  leaving its number as a word (`% W`, so no theorem gains a hypothesis).
  A read is total, as the EVM's is: nothing says which offsets are within
  the data, a real call finds zeros past the end, and a kernel that must
  not read there requires so once, before its loop (a requirement cannot
  sit in a body). A function takes the call first, `(cd : Call)`, and
  writes `cd (wadd base (wmul 32 i))`, `dataSize cd`, `callValue cd`;
  `Build` has `read`, `calldataSize` and `sentValue`. The lower check
  takes the node of each of these from the witness (`ccall`), with the
  offset exactly the node read. `examples/calldata` reads an array as
  Solidity's ABI lays it out, with Solidity's checks (`sumChecked`,
  `hornerChecked`: the length and offset below 2^64, the data long enough,
  no value sent) and without them.
- A hash is no function defined here. A call also carries the chain it
  runs on (`Chain`, a field of `Call`, in `Lang.lean`), which gives the
  hash of any bytes, and nothing is assumed of it: every theorem holds for
  every hash function, and the EVM's is Keccak-256. What a precompile
  computes goes into `Chain` the same way, later. `Call.hashWords` is the
  chain's hash of some words' bytes, as a word; the node `keccak args`, the
  function `keccak cd [a, b]` of `Plain.lean` and KECCAK256 in `Evm.lean`
  are all that (`Build` has `hashWords`). The model's KECCAK256 hashes
  the bytes of memory from an offset on, any offset and any length
  (`bytesAt`); `wordBytes_eq` and `bytesAt_words` say the bytes of whole
  words there are the words' bytes. The lower check follows it at a literal offset and length over
  words whose tags are the node's arguments, in order (`ccall`, with
  `checkOuts`); the upper rule says a hash is the source's where each
  argument is exactly the source's (`exactArgs`). The optimizer stores the
  words at offset 0 and hashes them there each time (`LOp::Hash`); what
  else it keeps in memory starts after the words returned or the widest
  hash, whichever is more (`Lowered::scratch`). The reader takes a hash
  of one word or of two (`E.hash1`, `E.hash2`). A hash may also take
  bytes of words: the node `hash args cuts`, where each cut is a first
  byte and how many (`cutBytes` and `Call.hashParts`, in `Lang.lean`),
  and the function `keccakOf cd [(word, start, len), ...]` of
  `Plain.lean`, of any number of parts: in `Expr.lean` the words are a
  chain of `E.more` down to `E.last` inside `E.hashOf`, an expression of
  its own shape and no nested list, and `E.den` with `E.dens`, `comp`
  with `comps` and `comp_ok` with `comps_ok` go down it together. The
  optimizer holds a hash's parts as a number for the list
  (`graph::Parts`), so that a node stays a small value to copy. A value of 16 bytes is then the first 16
  of a word, whatever the rest is, so a hash is kept as the word
  KECCAK256 leaves and nothing is masked. The upper rule is the one for
  whole words, with the cuts the same. The optimizer lays the bytes out
  from `window` on, each word stored so that its bytes come in place
  (`Builder::hash_of`): it keeps what the bytes of that stretch hold, by
  region, and does not store again a part that is there (a region
  forgets at a loop, a call or a hash of whole words; the sides of a
  branch start with what was held before it, and after it what neither
  side changed is held (`build_ops`); a loop's
  body starts with the parts that are components of the state no turn
  changes and no store of a turn runs over, which are stored once
  before the loop: `LoopIds::pre`, 9 gas a turn off the tree loop of
  `tests/hash`, 230 to 221, for 12 on a call of no turn); a part of one
  byte, the last of its word, is an
  MSTORE8; a word stored whole runs over what lies beside its part, so
  the stores go in an order where each part is written after every
  store that runs over it. Two parts that are a `choose` on a bit and
  its mirror, of a word and a calldata word each read by nothing else,
  take no branch (`LOp::HashPair`, with `LOp::Sel` and `LOp::Data`): the
  word is stored at `place + (bit << k)` and the calldata word's bytes
  are copied to that place XOR the length, which the store may have run
  over. `examples/merkle` checks
  a Merkle path, its depth an input, beside Solady's and OpenZeppelin's
  libraries; each `Statements.lean` with a hash says that the theorems
  hold for every hash function.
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
- `choose` on a bit takes no branch where its two results are the two
  words of a hash, each read by nothing else: `keccak [choose b o0 x,
  choose b x o1]` (`LOp::HashAt`, with `LOp::Sel` for the two, found in
  `lower_graph`). `o0` is stored at 0 and `o1` at 32, then `x` at
  `32 * b`, an MSTORE at a place that is a node. The lower check has one
  rule for it (`cstore`, in `Check.lean`; `cstore_next`): the offset is
  exactly a node that shifts a bit node left by the number 5, memory
  holds exact words at 0 and 32, and the witness names the two `ite`
  nodes that memory holds afterwards. A bit is what `isBit` accepts, a
  node that is 0 or 1 whatever it is computed from: `lt`, `slt`, `eq`,
  `iszero`, or `and` with the number 1 (`isBit_sound`). The shift and its
  5 are nodes of the kernel of words that stand for no source node and
  have no entry. The two fixed stores go before the bit is computed where
  the hash follows it at once (`Builder::ahead`), which lets a
  comparison take the word they read last. `Gen.storeMutants` writes the
  cases only this rule refuses, with the kernel of words told to agree
  with the code up to the store: the bit shifted by 6, a word that is no
  bit (an XOR for a comparison, a mask of 3 for the mask of 1), and the
  two nodes exchanged. A level of a Merkle path went from 146 gas to 121
  with it, where Solady's is 125 (`examples/merkle`; `verifyAt` there
  takes the bit from the leaf's index). Any other `choose` in a loop's
  body is refused with a message: a branch there has no rule.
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
- A body's own `loop` nodes mean the loops of the bodies before it in the
  kernel's list (`loopsBelow`, in `Lang.lean`: `turn` and `turns` take the
  loops a body sees, and `loopsOf` is `loopsBelow` of all the bodies). So
  no loop is defined by itself, and a body that holds no `loop` node means
  what it did. The rules name those loops and ask nothing of them:
  `loop_sound`, `entry_transfer` and `exit_transfer` take them as `Lb`,
  `turn_rel` and `body_rel` take the two kernels' and that they are
  related as the body's own bounds say (`LoopsRel` over the body's
  `Frame.invs` and `Frame.fns`), and `Rels` gives each body the bodies
  below its place (`seen_rel`: those that stand for a body of the source
  before its own). `Prog.comp_ok` is stated of `loopsBelow` itself.
- A function of the kernel is a body laid out once and called. What the
  bodies compute is `Loops`, a structure: `turned` for a body as a loop
  and `called` for it as a function. A `call` or `wcall` node is one
  result of body `f` on some arguments, and its meaning has a name of its
  own, `applied`: the values of the body's `next` nodes where its
  parameters are the arguments (`callEnv`). No reader has to see a call
  in a loop of one turn. `Build` has `fnOf`, `Fn.call` and `inPlace`
  (the same kernel with each function written out where it is called:
  another kernel, with a theorem of its own).
- The rule for a call is `Call.lean`. A call puts the arguments and a
  return address on the stack, the first argument on top and the address
  over it, and jumps to the function's entry; the function ends by
  jumping to that address with its results in the arguments' place, the
  first on top. The function's code is checked once, from its entry,
  with only its own slots known: the arguments and the return address
  are its parameters (the address is the parameter after the arguments,
  which the body must not read: `paramFree`), and the check ends at a
  JUMP whose target is exactly that parameter (`retOk`, `ret_in`). What
  lies under those slots is the caller's: no instruction reaches under
  the slots it takes (`execI_under`), so what is proved from a stack is
  proved over anything (`Back`, `back_under`). `FnCode` is what that
  gives, of the code alone, and `fn_code` proves it; `call_to` is the
  rule at a call (`callOk`: the argument slots exactly the nodes, a
  literal return address that is a JUMPDEST, the results the `wcall`
  nodes). Rules that end in `_to` (`seg_to`,
  `loop_to`, `forkVal_to`) are those of `Sound.lean` and `Loop.lean`
  said of any set of machines that goes back a step (`Back`) and not of
  reaching one outcome: a function's code is followed with them, and a
  turn of a loop that calls. `under_to` puts aside the slots a loop's
  code does not see, a function's return address or a value read after
  the loop, so that only literals and calldata words lie under a loop's
  state as before. `Gen.tamperCalls` writes the five cases only these
  rules refuse (`tests/control`, `make tamper`).
- A call leaves the caller's memory outside what the function may write.
  The checker only adds to the writes it remembers, and memory changes
  only where the writes added reach (`cstep_grew`, in `Frame.lean`: the
  frame of each instruction of the model, `execI_frame`, and what each
  rule of the checker adds for it). So a stretch of code whose added
  writes all lie in a region leaves every byte outside it (`writesIn`,
  `Kept`). A function's code is proved of the sets of machines that go
  back a step that keeps memory outside its region (`BackIn`; `seg_in`,
  `forkVal_in`, `loop_in`, `under_in`, `call_in`, `ret_fn_in` are the
  `_to` rules for a region, each piece with its `writesIn` check), so
  `FnCode` says the region with the rest: the code comes to the return
  address with memory as it was outside `R`. The generator computes the
  region from the writes of the function's pieces, those of the
  functions it calls among them (`regionSub`), and writes it as
  `region<i>`. After a call the caller's state remembers what it did,
  under a write no longer known over each stretch of the region
  (`gone`, `memOk_gone`): a write made before the call where the
  function may have written is hidden, not dropped, so that no older
  write shows again. `tamper-calls` has the case: the state after a call
  without those, where the caller's own word is found again
  (`tests/control`, `twoHashes`). Each unit of code, the kernel and
  each function, keeps its tables in memory of its own after the words
  any of them hashes, so that a loop whose turn calls a function reads
  its table after the call (`hashRounds`).
- A function may write its results where it is told, and leave none on
  the stack: which is the optimizer's choice, and the source's function
  returns values either way. It is then given an address, the parameter
  after its return address, tagged `.base k off lo hi`: `off` past
  parameter `k`, which is at least `lo` and below `hi`. Those bounds are
  the function's to ask and the call's to give (`callOk`: the address
  is a literal within them); with them a sum of the address and a number
  is a word (`cslot`), a store there is a write at `Place.past`
  (`placesOf`), and what the function reads at literal offsets below
  `lo` is not hidden by it. The function's region has stretches past
  the address too (`Span`, `spanAt`; `seg_at` and `forkVal_at` are
  `seg_in` and `forkVal_in` for such a region). `FnCode` says the rest:
  memory is as it was outside the region, and where the function's
  writes at its last JUMP (`exit<i>`), read with the address given, find
  bytes of a node of the body, memory holds those bytes of what the node
  is on the arguments (`landed`, `land_bytes`). After the call the
  caller remembers them as writes at literal offsets, each of a `wcall`
  node (`landOk`, `memOk_land`), over the writes no longer known that
  cover the rest of the region. The generator reads what landed from
  the function's exit, byte by byte (`afterCall`). The optimizer makes a
  function so where every call of it is made by code laid out once, the
  kernel's own or another function's, and by no turn of a loop, and
  its results are each read once, as consecutive parts of one hash from
  their first byte (`Fed`, `fed_hashes`): the hash gets memory of its
  own in the memory of the code that calls, the parts no call writes
  are stored before the first call, and each result is stored as a whole
  word, the first lowest, so what a store runs over is what the next
  result, the next call, a part stored later or nothing of the hash
  writes. A part that a result's store runs over, one after the results
  that is shorter than a word, is stored after the last call
  (`Fed::late`): the four bytes of a counter after the 48 nodes of the
  FORS trees. A part of the hash that is computed must be computed
  before the first call, or the function is not made so: the source
  binds it with a `let` before the calls. Neither needed a rule or a
  change to the generator: a store after a call is a store, and a call
  in a function's code is `call_in` with the same `callOk`, the region
  of the function called inside the caller's (`regionSub`).
  `examples/sphincs` has the case, a layer's leaf: 16 calls of
  `chainBlock` fill 1,024 of the 1,056 bytes one hash takes, where 64
  results on the stack cannot be laid out (`--land 0`, measured on the
  leaf as a kernel of its own); `tests/control` has `landThen`, a hash with a part after
  the results, and `landIn`, the same hash in a function that is called
  twice. `tamper-calls` has what only these rules refuse: the
  function writing a result one byte beside its place, a call that gives
  an address below the bound, a state after the call that says the
  results lie elsewhere, a region one byte short. Not done: a call or a
  loop in such a function, an address that is no literal at the call, a
  result that is no node of words exactly (`landed` asks an `.is` tag),
  and a statement of such a function's code in plain bytes, with no
  `landed` in it.
- A call of more than four operands is arranged with no search: each
  operand in its turn, a number pushed and a value copied (`arrangements`).
  The search for a call's operands went ten moves deep, which six
  operands do not come back from. One that finds nothing in
  `CALL_LAYOUTS` layouts gives up: its arguments are out of a DUP's reach.
- Each artifact with a function keeps the function's code as a statement
  of its own, `fn<i>_returns`, about the code alone: entered with the
  arguments and a return address that is a JUMPDEST, over anything, it
  comes to that address with the results. `fnRel<i>` says those results
  are the source's function's on related arguments. The inlined form in
  a Solidity contract is to use the first.
- A function in an ordinary Lean function is one marked `@[plain_fn]`
  (`Read.lean`, untrusted): a function of numbers that returns a number
  or a tuple of them. It may take the call too, `cd : Call`, where it is
  given the call the kernel's function is given: the call is no argument
  of the kernel's function. The reader keeps it a function where another calls
  it: `Prog.fn` and `Prog.call` in `Expr.lean`, whose meaning takes what
  each function computes (`Fns`) and whose nodes are `wcall`s; the
  arguments and results are words. `plain_kernel f` then declares a
  second kernel, `f.placed`, with every function written out, where
  that can be read; both theorems state `f`. `plain_kernel f called`
  declares no second kernel: the leanSPHINCS verifier is read so, since
  its kernel with every function written out, 24 trees and 48 blocks of
  chains in a line, took 20 s and 2.5 GB to read and no build lays it
  out. `adder lean ... --placed
  <graph>` lays out both and keeps the cheaper by gas over `--runs`
  calls plus 200 a byte, `<name>.form` says which, and the artifact
  file's `function` states the code by the function whichever it was
  (`Gen.main`'s last argument names the reader's theorem). Measured: the
  sponge with the permutation called is 6,589 B for 12,805 B and 13,362
  and 26,644 gas for 13,276 and 26,638, kept below about 200,000 calls;
  `twoPowersPlain` is kept in place (172 B and 244 gas for 171 B and
  321). A function's body is lowered with the kernel's own search over
  its reductions (`lower_fn`): without it the permutation as a function
  kept 194 ADDMODs for 92 and cost 1,000 gas more. Those two sponges
  were written with `Build` and are no longer kept: `examples/poseidon2`
  is the sponge as an ordinary function with `permutation` marked
  `@[plain_fn]`, called: 6,593 B, 13,398 and 26,682 gas, 77 on a revert.
  A function read from an ordinary function takes and returns words,
  where the `Build` function took residues, so each call reduces what
  it passes and gets: 25 gas a call here. In place that function is
  27,072 B (the shared copy has no stack layout, and as written every
  constant is pushed where it is read), which is not kept.
- A function may branch: the sides meet before its one return. The
  generator proves what holds from the join first, inside the function's
  own proof (a `have`), where a kernel's join is a theorem of its own:
  `forkVal_to` and `choose_sound` are the rules, and no rule was added
  (`twoPicks` in `tests/control`).
- Still not laid out: a requirement in a function; a function of a
  contract of several functions. A requirement in a
  function needs a meaning in `Lang.lean` for what a call does where the
  body's requirement fails, a second way out in `FnCode` (it reverts
  with that data), the order of the caller's requirements and the
  function's (`FailsAt`), and the same in `FnRel` and in the reader.
  Until then a function gives the condition as a result and the caller
  requires it.
- A loop's count is a node (`loop b count init j`: as many turns as node
  `count`'s value), not a calldata offset: an array's length is read at an
  offset that is computed. The lower check enters a loop with the counter
  exactly that node, and the upper rule for a loop's result names a fact
  about the count first. The optimizer loads a count that is a calldata
  word where the loop starts, as before; one that is computed it moves
  there (`enter`, scheduled so that no dead copy stays under the state).
- In the upper check a component of a loop's state has a bound, or 2^256,
  which no word reaches, for one kept as a word (`CompRel`): there the
  kernel of words and the source have the same word, and the facts about
  it are `is` facts. The turns left are a word both sides agree on. A
  `Build` kernel marks its words by where it puts them (`loopOf n init
  winit`: residues, then words; `Turn.left` is the turns left).

- A kernel's field arithmetic is modulo one number, its modulus
  (`Compiled.modulus`, in `Lang.lean`): the BN254 scalar field's order `P`
  unless the kernel names another, with `modulo m` in `Build` (before
  any node: after one, or inside a loop's body, it leaves the modulus 0,
  which the exporter, the optimizer and the generator refuse and of which
  no theorem is stated, since what the kernel holds was written for the
  modulus it had) or by being a function written with `Mod.add m a b`, `Mod.mul`, `Mod.neg`, `Mod.of`
  and `Mod.entry` of `Plain.lean` (`fadd` and the rest are those at `P`).
  Write "modulus", not "field": it need not be prime. Every definition
  and rule that reduces takes the modulus first (`μ`), and the proofs ask
  only that it be above 0 and below 2^256 (`class Modulus`, in
  `Sound.lean`). A generated file computes with a literal (`abbrev μ`),
  proves it the kernel's (`modulus_ok`) and states its final theorem with
  `(compile K).modulus`, so that `denote` and `outcome` match it as
  written. The functions of a contract each have their own: the
  dispatcher computes words and takes the default, and `empty_transfer`
  changes modulus with the kernel (`examples/algebra`, `mixed`). The
  graph text names a modulus other than the default on a `P <hex>` line,
  and `FGraph::modulus` carries it through the optimizer. The reader
  refuses a function with two moduli, a modulus of 0, and a loop that
  starts from a number not below the modulus (`ReadTest.lean`);
  `waddmod` and `wmulmod` on words take any. Each `Statements.lean` pins
  its kernels' moduli with `rfl`.
- A product is left unreduced like a sum: a plain MUL where the bounds of
  its operands multiply below 2^256 (`LOp::Mul`), and the upper check's
  rule for a `mul` of words says it stands for the field product, within
  the product of the bounds. The lower check needed nothing: MUL is a word
  instruction (`cword`). With a modulus of 31 or 64 bits most products
  fit; with BN254's only one with a constant up to 5 does. Where to reduce
  is the search's choice, as for sums: a product at once (a MULMOD, as an
  output, a branch's condition and what a loop carries always are), and,
  where products of residues fit, each calldata word before anything reads
  it (`early`), which is tried for all of them together first, since one
  alone never pays. A product left unreduced that a MOD then reads is
  made a MULMOD (`reduced_products`). The Rust check lifts a MUL with its
  bound (`WNode::Mul`).

- A value is a field element or a word. A field element is a residue: the
  bytecode may hold any word congruent to it, and reduces only where the
  exact word is read (a comparison, an output, a negation). A word is exact:
  `word`, `num`, or `op o args`, what one of the EVM's pure instructions
  leaves from other words, the first on top of the stack. `Op.eval` in
  `Lang.lean` says what each leaves, and `execI_op` proves `Evm.lean` does
  the same; the signed ones share their definitions, so only a run against
  revm on the edges of the signed range checks those. `ofWord` reads a word
  as a field element. One rule and one proof cover every `op` (`cword`): a
  new instruction (BYTE was the last) is a line in `Op`, `Op.arity`, `Op.eval`, `instrOf` and
  `Evm.lean`, and a case in `execI_op`, `Op.eval_lt` and, if it commutes,
  `Op.eval_comm`. Whether an ADD is a field sum is the upper check's
  matter: the fact about its node says so, with a bound. The lower check
  keeps no bound for a computed word, so the optimizer must not assume one
  there either.

The language today is part of the target: `input`, `const`, `add`, `mul` and
`neg` modulo the kernel's modulus, the word operations above, `ite`, `loop`
with `pick`, `require`, and what a call brings: a calldata word at a
computed offset, the data's length, the value sent, and the hash of whole
words or of bytes of words. A loop's count is a
node of the kernel, its state is residues, words or both, its body sees
only its state and the turns left. A function is a body called on some
arguments; a loop inside a loop is a loop in a function the outer loop's
body calls. A revert carries
bytes fixed in the kernel. Memory a kernel writes, a value a turn of a
loop computes kept in memory for the next and precompiles are goals, not
features.

## Commands

```bash
make build                             # Optimizer, EVM runner, example crates
make test                              # Rust unit tests
make lean                              # Checker and its soundness proof
make rules                             # Tests, the library, then the check of each kernel under tests/
make check                             # All of the above, then every example's check
make -C examples/poseidon2 check       # Lean proofs, tamper rejection, EVM comparison
make -C examples/poseidon2 regen       # Rebuild the proved artifact (about half a minute)
make -C examples/poseidon2 proofs      # Only its Lean file, after a checker change (seconds)
make -C examples/poseidon2 huff        # A direct call beside the Huff contract as deployed
make -C examples/poseidon2 evm         # Unproved flat and loop builds (about 5 minutes)
make -C examples/poseidon2 forms       # The sponge with the permutation called and in place: which is kept
make -C examples/poseidon2 verbatim    # Fragment, wrapper, and inlining into solc's IR
make -C examples/poseidon regen        # T3, from its second graph too (about two and a half minutes)
./target/release/evmrun prof <code> <nwords>   # Gas by opcode
./target/release/evmrun split <code> <nwords> <count> [...]   # Where the gas goes: computing, copies needed, SWAP and POP, jumps, calls
./target/release/evmrun stretches <code> <calldata> <opcode> <n> ...   # One call's gas cut after the n-th run of an opcode, for each n
./target/release/evmrun cost <code> <gas file> <nwords> <count> [...]   # The optimizer's cost model beside the runs: any difference fails
make -C tests/control cost             # That check for one directory's artifacts (part of its `check`)
```

Needs `cargo`, `lake` (Lean 4.33.0) and `forge`; `verbatim` also needs solc
0.8.34 (`SOLC=<path>`). There is no Go and no Python here: write tooling as a
subcommand of `adder`, or of the example's crate when it serves one example.
The exception is anything that must run the checker itself, which is Lean
(`formal/Adder/Gen.lean`). Run `make check` before calling a change to
`formal/`, `src/` or an artifact done. For documentation-only changes, build
nothing.

Ask before running anything much longer than `evm`.

## Architecture

Pipeline: Lean source -> graph text -> shared copy -> lower -> codegen ->
bytecode, kernel of words, facts and witness -> `Gen` (runs both checks,
writes the artifact file) -> one `decide +kernel` per segment and per 400 facts -> `seg_sound`,
`last_sound` and `refine_outcome`. For field arithmetic in a straight line
the Rust check (`lift.rs`) runs first.

- `formal/Adder/`: the Lean library. `Lang.lean` (the language and `eval`),
  `Build.lean` (writing a kernel with `do`), `Export.lean` (graph text),
  `Evm.lean` (opcode semantics with a program counter), `Trie.lean` (lookup
  the kernel evaluates quickly), `Check.lean` (the checker), `Sound.lean`
  (its soundness), `Refine.lean` (the upper check and its soundness),
  `Loop.lean` (the rule for a loop with an input number of
  turns), `Frame.lean` (what a stretch of checked code leaves of memory,
  and the rules for a region), `Call.lean` (the rule for a call of a
  function of the kernel, and what a function's code does as a statement
  of its own),
  `Dispatch.lean` (the rules for a contract of several functions),
  `Plain.lean` (the arithmetic of a kernel written as a function),
  `Expr.lean` (such a function as a body and as nodes, and that they
  agree), `Read.lean` (untrusted: reads the function, `plain_kernel`),
  `ReadTest.lean` (what the reader reads and what it refuses),
  `PlainProps.lean` (what `Plain.lean`'s definitions come to, for proofs
  about functions written with them, and a loop taken several turns at
  a time),
  `Gen.lean` (untrusted: writes artifact and tamper files).
- `src/`: the optimizer, a library plus the `adder` binary. `graph.rs`
  (hash-consed graph, its text form, the Rust recorder), `period.rs` (loop
  detection), `lower.rs` (ADD vs ADDMOD from value bounds), `words.rs` (the
  kernel of words and its certificate), `hint.rs` (the certificate of a
  kernel of words lowered from a second graph of the function, found by
  linear algebra), `codegen.rs`
  (stack scheduling by beam search; standalone and fragment forms; its
  `structured` child lays out branches and input-counted loops and writes
  the plan), `lift.rs`
  (bytecode back to a graph, the Rust check, the witness for Lean), `yul.rs`
  (wrapper object, IR function replacement, driving solc on Yul).
- `evmrun/`: a workspace crate over revm (Osaka) for gas profiles,
  differential runs and calls across several contracts. Library and binary.
- `examples/<name>/`: one worked example each, with its own Makefile:
  `poseidon2` (the Poseidon2 sponge of a Solidity library, an ordinary
  function that branches and reverts with a custom error, its
  permutation a function that is called; its baselines are that library
  built by solc and, for two and three inputs, the Huff contract of
  zemse/poseidon2-evm as deployed, each behind a Solidity caller; its
  crate holds the permutation in Rust for the unproved `evm` and
  `verbatim` targets), `babyjubjub` (a public-key check with comparisons and
  requirements, taken from a Solidity library, alone and as a contract),
  `math` (word arithmetic only: the 512-bit `mulDiv`, with `Build` and as
  an ordinary function, one-line library functions, and the product in the
  binary field of 2^128 elements as leanVM writes it, a bit at a time and
  by integer products, against a Solidity that follows the definition
  and leanVM's vectors), `algebra`
  (field arithmetic written plainly, for what sharing and folding save,
  and as an ordinary function; a round over the Goldilocks prime, and a
  contract of that and a BN254 function; the products in two extensions
  of the KoalaBear field, as their definitions read and, on elements
  packed in one word, as sol-whir-p3 computes them, beside that library), `calldata` (an array read from
  calldata: its sum, a state of words, and a polynomial by Horner's rule, a
  residue and a word, each with Solidity's checks and without; inputs laid
  out as the ABI does come from its crate), `merkle` (a Merkle path of Keccak-256
  read from calldata, its depth an input, with Solidity's checks and
  without, and one hash of two words; its baselines are Solady's
  `MerkleProofLib` and OpenZeppelin's `MerkleProof`, each behind one
  external function, and a Solidity loop written here for the path by the
  place of its leaf; its crate writes paths with the answer expected) and `poseidon` (the Poseidon of circom's
  library, T3, as an ordinary function, built from a second
  graph its crate writes, the partial rounds with fewer products; its
  baseline is the code
  deployed for poseidon-solidity's library, not a build of ours: solc
  0.7.6, which it is built with, does not run on this machine, and
  solc 0.8.34 via-IR makes the T3 source 58,278 gas and too large to
  deploy), and `starknet` (a periodic column of the Cairo verifier,
  `PedersenHashPointsXColumn`: a polynomial of 512 coefficients modulo the
  Stark prime by Horner's rule, a fold over the table of coefficients,
  with the theorem that it is the polynomial's value; its baseline is the
  code at the column's address on mainnet, and its crate reads the
  coefficients from the Solidity source; also as a contract that reverts
  where the one deployed does) and `sphincs` (the leanSPHINCS verifier,
  whole, as one function, `Sphincs/Verify.lean`, proved: the checks of
  the verifier's code in its order, the decoder's and its own two
  reverts with their bytes, then `accepts`, a function that is called,
  with the scheme's own hashes, of 64, of 48, of 804 and of 1,056 bytes:
  a FORS tree is a function called 24 times and a layer one called three
  times, its 64 chains in a function of four that is called 16 times and
  writes their ends where the leaf's hash takes them. `make diff` runs
  it beside the verifier's own code, built with its settings, called
  directly and from a Solidity contract: on the verifier's six known
  answers, on eight signatures with one digit changed, on calls the
  checks refuse, each with the bytes it must revert with, on 200
  signatures the example's crate signs (`sign.rs`, a signer trusted for
  nothing, which signs the known answers again from their seeds) and on
  each of those 24 times with one bit changed, in every part of a
  signature, the root and the message; `make gas` prints both by stretch and by unit
  with `evmrun stretches`. It looks at no selector and has no early
  `false`; that it is EthLib's definition is not proved, and no `cost`
  compares it, since no call can be made to take its costlier path. In
  `spec/` and `baseline/`, the definition and the verifier themselves,
  which `make spec` runs on the known answers and on the eight
  signatures both must refuse; and, in `model/`, the model of `Evm.lean`
  itself beside revm on codes assembled by hand, with EthLib's
  Keccak-256 for its hash: `make model`).
- `tests/<name>/`: kernels written to take a rule of the checker or a path
  of the optimizer, in the shape of an example, with its Makefile:
  `straight` (field arithmetic in a straight line: `mix`, sixteen wide
  constants each read twice, which do not all fit on the stack, so that
  the less read are kept in memory, the one artifact that takes
  `store_beyond`; `sixteen`, sixteen rounds written out, built
  straight-line and, the round found again by `period.rs`, as a loop of
  a fixed number of turns over a table, the one artifact that takes
  that path; and `sixteenBuild`, the same rounds with `Build`, the same
  bytes, for `Agree.lean`. A round there starts from products, so that
  every turn is lowered alike: where the first reads calldata words the
  loop is refused, "iterations lowered differently"),
  `control` (a loop that reads a table, as an ordinary function, whose
  bytes each check compares with those of the same loop written with
  `Build`, and a table loop written with `Build` over the Goldilocks
  prime; kernels with functions: a loop whose turn calls a function that
  calls twice a function that holds a loop, a function that branches,
  called twice, a function called twice that is kept in place, one with
  a chain of tests that is a jump by a table, `twoWaysPlain`, and that
  chain in a kernel's own code with a side that has no code,
  `skipWayPlain`; functions that write memory, one called in every
  turn of a loop that reads a table, one after the kernel's own hash;
  and a function that writes its results where a hash takes them,
  `landThen`, whose hash has a part after the results, `landIn`,
  where the calls that write are made by a function's code, and
  `landWays`, where the function that writes jumps by a table on a
  masked node and its sides join with what both wrote), `hash`
  (three pieces of the leanSPHINCS verifier, hashes of bytes of words,
  of 64 bytes and of 48: a tree's climb written out, `climb8`, whose
  tamper file has the cases only the rules on bytes of memory refuse,
  and as a loop whose head keeps bytes of a word no turn changes,
  `climb`, kept four turns at a time; and three steps of a chain in a
  line, `chain3`; its baseline is the verifier's own statements for the
  same pieces behind Solidity functions, `Pieces.sol`, built with the
  verifier's settings, and its crate writes paths and chains).

### Compiler and Examples

The root holds only code that works for any kernel. Everything about one
kernel lives in `examples/<name>/`: its Lean source and statements
(`formal/`, a Lake package that requires `../../../formal`), its constants,
its Solidity baseline (`baseline/`), its crate (`rust/`, a workspace member:
any Rust-source variant and the example's generators), and its proved
outputs (`artifacts/`). Never name a kernel, a constant table or a baseline
contract in `src/`, `formal/Adder/` or `evmrun/`, an example's or a
test's.

`examples/` holds only what someone would deploy: a function that exists
elsewhere, with a baseline that is not ours where there is one (a library
as deployed, a verifier's own code). A kernel written to take a rule of
the checker or a path of the optimizer is a test and lives in
`tests/<name>/`, a directory of the same shape at the same depth, so that
its Makefile and its Lake package read the root as an example's do. A
test's baseline is a Solidity version written here. The README's tables
of gas are made from `examples/` alone. `make rules` checks the library
and the tests, and `make check` goes on to the examples: after a change
to the checker, run the first before waiting for the second. `Cargo.toml`
names `tests/*/rust` among the workspace's members, since `tests/hash`
has a crate (cargo refuses a pattern that matches nothing), and sets
`autotests = false`, since cargo would take `tests/` for the tests of the
`adder` crate.

`adder` reads a graph file and nothing else. A new source front end writes
that text; it does not add a subcommand.

### Trust Boundary

A bytecode theorem rests on exactly three things a person must read: the
kernel's Lean source, `Lang.lean` and `Evm.lean`. Keep it that way. For a
kernel read from an ordinary function the three are the function,
`Plain.lean` and `Evm.lean` (with `Call` and how a word of its data is
read, `W`, `P`, `Outcome`, the bytes of an error and `maskFor` from
`Lang.lean`): the kernel language is not among them. Say in each
`Statements.lean` which it is.

- A final theorem is about every call: it takes `cd : Call` and no
  hypothesis. The data is bytes, each read `% 256` whatever number the
  function gives (`bytesAt`), so a word of it is a word by proof. Do not
  bring back a hypothesis on the call to make a proof pass.

- The hash is a parameter: `Chain` in `Lang.lean`. Which bytes a hash of
  parts takes is `cutBytes` there, and `keccakOf` in `Plain.lean`. A theorem about a kernel
  that hashes says nothing of Keccak-256 itself, and that KECCAK256 on a
  real chain is the model's (the bytes of memory, in order, and the
  digest as a word, big end first) is checked only by runs in revm: of
  each artifact against its baseline, and of the model itself with
  EthLib's Keccak-256 as its hash (`examples/sphincs/model`).

- What a call of a function means is part of what is read of a kernel
  written with `Build`: `applied`, `callEnv` and `loopsBelow` in
  `Lang.lean`. A function read from an ordinary Lean function adds
  nothing to read: `@[plain_fn]` is the reader's, and the theorem states
  the function that calls, as written.
- A kernel's modulus is part of what is read: `Compiled.modulus` and its
  default in `Lang.lean`, the `Mod` operations in `Plain.lean`, and the
  `rfl` line in the example's `Statements.lean` that pins it.
- Treat every edit to `Lang.lean`, `Plain.lean` or `Evm.lean` as a change
  to what is trusted: say so, and keep the model on the safe side (fail on anything not
  modelled) rather than guess at behavior.
- Never weaken `Check.lean` to make an artifact pass. Fix the optimizer or
  the witness.
- No `sorry`, no `native_decide`, no new axioms. Theorems depend on `propext`
  and `Quot.sound` only; pin each final theorem with `#guard_msgs` over
  `#print axioms`.
- Lean core only: no Mathlib and no other dependency in `formal/`.
- Nothing in `src/` is trusted, so it needs no proof, but `lift.rs` shares no
  code with `lower.rs` or `codegen.rs`. Do not factor helpers across that
  line: the Rust check is only worth having while it is independent.
- `Gen.lean` is untrusted too: whatever it writes, the kernel checks.

### Checking in the Kernel

`decide +kernel` is slow and keeps what it computes, so the shape of a check
decides whether it runs at all. Measured on Lean 4.33 (some of the files
named below are no longer kept, the permutation's, the sponges written
with `Build`, T4's and the one-time leaf's: the figures are of when
they were):

- Time and memory grow with the work one `decide` does. Never state one
  `decide` over a whole run: cut it into segments (400 steps costs about 0.3 s
  and 150 MB) and join them with `seg_sound`.
- Never look something up by walking a list: that made the old checker
  quadratic. Use a `Trie` literal, and tie it to the list it stands for with
  one linear check (`graphOk`, `tableOk`).
- Keep big data out of the elaborator's reach. The bytecode is one number
  expanded by `bytesOf`, and `code` is `@[irreducible]`: anything that makes
  the elaborator unfold it hits the recursion limit. State generated theorems
  so that their types match syntactically.
- Define kernel-evaluated functions by structural recursion, with `Nat.beq`
  and `cond` rather than `if` on a `Decidable` where it is hot.
- `tableOk` over a whole code was the heaviest single evaluation (about
  8 s and 2.4 GB for 6 KB of code, and the peak of every large file). A
  code of two pieces or more is checked a stretch at a time: `pieceOk`
  (`Check.lean`) is `tableOk` for a stretch between two instructions,
  `tableOk_split` (`Sound.lean`) joins a stretch to the rest, and each
  stretch is its high bytes of the code's number, a shift
  (`bytesOf_split`), so nothing is written twice. `CtxOk` still asks
  `tableOk` of the whole code. The stretch is 1,024 bytes
  (`Gen.tablePiece`, with what was measured): from 256 to 4,096 the
  table no longer sets the peak, and the time falls a little with the
  size. A tamper file cuts a mutant's table the same way: the Starknet
  column's, 22 s and 5.8 GB before, takes 18 s and 1.9 GB.
- Lean checks theorems in the background by default, and what one
  evaluation computed is then not given back before the file ends: many
  small evaluations peak as high as one large (T4's table in 62 pieces,
  6.3 GB for 6.4 GB in one). A file whose table is cut sets `Elab.async
  false` from there on, and so does one of 512 bytes or more whose table
  is one piece: the one-time leaf of 965 bytes took 3.6 GB in the
  background and 2.4 GB one check after another. What sets that 2.4 GB
  is the last piece's check of the hash of 1,056 bytes, each byte looked
  up among the hundred writes the 16 calls left (`byteTag`, 2.9 s and
  0.7 GB): bytes hashed times writes remembered. That costs a few
  seconds where the checks overlapped (T4 with the table cut: 46 s and
  5.8 GB in the background, 50 s and 3.6 GB one after another).
- The whole leanSPHINCS verifier's file (3,888 B of code, 631 KB, 314
  checks) takes 44 s and 2.9 GB. The imports are 1.3 GB of that, the
  tries and the table bring it to 1.85 GB, and one check takes it from
  1.86 GB to 2.82 GB in 6 s: a layer's segment with the hash of 1,056
  bytes, each byte looked up among the 98 writes remembered there. To
  drop the 32 of them no later read finds, with `memSub` and `memOk_sub`
  from the generator alone, gains nothing: that check by itself peaks at
  2.85 GB, since it looks up every byte of each write kept in the
  longer list. A rule that drops a write a later one covers would be
  new in `Check.lean`, and is not built. The verifier's `tamper-calls`
  file, 13 cases with the code's whole table each, is 1.46 MB and takes
  110 s and 3.6 GB, the peak of `make check`. Reading `Verify.lean`
  takes 5 s and 2.2 GB; with `verify.placed` declared too it took 25 s
  and 4.5 to 4.9 GB, the peak of a `make check` that builds the sources.
- Measured, a file's time and peak memory, before the table was cut and
  after: the permutation 20 s and 3.4 GB, then 20 s and 1.2 GB; its loop
  build 14 s and 2.2 GB, then 17 s and 1.3 GB; the 12.8 KB sponge 42 s and
  6.6 GB, then 45 s and 1.8 GB; with the permutation called 21 s and
  3.6 GB, then 24 s and 1.2 GB; Poseidon T3 of 10.7 KB 30 s and 5.6 GB,
  then 28 s and 2.7 GB; T4 of 16.3 KB 58 s and 7.7 GB, then 51 s and
  3.6 GB. The files are 0.4 to 1.1 MB.
- A certificate of sums costs more to check than one of nodes. T3 built
  from a second graph (13.3 KB, 1,432 entries, 786 of them sums with
  2,389 equations, a file of 0.9 MB) takes 61 s and 2.7 GB where the
  file before it took 50 s and 2.6 GB in the same run, and T4 (18.4 KB,
  1,918 entries, 5,817 equations, 1.6 MB) 89 s and 3.4 GB for 81 s and
  3.3 GB. The entries are checked in 15 s where 1,606 entries about
  nodes took 7.5 s; with 7,615 equations they took 24 s. The rest is two
  more pieces of table.
- A generated file is a `noncomputable section`: compiling the tries of a
  large kernel overflows Lean's compiler, and nothing in it is ever run.
- An equation that holds by unfolding a long term is stated for the kernel
  alone (`kernel_rfl`): the elaborator's check of the same `rfl` unfolds
  without sharing and timed out at a thousand `let`s.
- A lookup the kernel must do while comparing two terms goes inside a
  `match` on its result. The kernel unfolds the taller definition first, so
  a lookup left at the head of a term waits while the arithmetic beside it
  is unfolded to nothing.
- Lean's kernel, comparing two terms whose heads differ, unfolds the
  taller definition first, and arithmetic is tall: `(a + c) % m` with a
  literal `c` second is unfolded through `Nat.mod` into `Nat.ble m (a +
  (c - 1))`, which takes `c` apart one successor at a time. So the check
  that a function is its kernel (`f.link`) did not end for a `List.foldl`
  whose step is `Mod.add m acc c` over constants of a billion or more,
  where the same sums written out end at once: there the heads agree and
  the operands are compared first. With the constant first, `Mod.add m c
  acc`, the sum is stuck on `acc` at its first step and the fold of 512
  coefficients of 252 bits is read in 3 s (`examples/starknet`). The
  reader cannot tell this from the function, so `kernel_rfl` gives the
  kernel `adder.kernelSeconds` (120) and then stops with a message that
  says to write the constant first (`addWithin`, in `Read.lean`;
  `ReadTest.lean` has the case).
- The column's file is 703 KB for 19,077 bytes of code and took 33 s and
  6.9 GB; with the table cut, 30 s and 2.6 GB.
- A generated file names a body by its definition (`lowBody3`), never as
  the part of a structure found by a lookup: Lean's elaborator, asked
  whether `Body.nodes ⟨lowBody0, lowNext0⟩` is `lowBody0`, unfolded the
  1,190 nodes of the permutation and ran out of recursion. The lemmas the
  generator uses take the nodes and the next values as they are named
  (`calledOf_body`, `turnedBelow_body`, in `Call.lean`).
- The sponge with the permutation called is 6.6 KB, its file 555 KB, and
  takes 24 s and 1.2 GB, where the one in place takes 45 s and 1.8 GB.
- Reading the permutation written with round functions and folds (634
  bindings, 1,414 nodes) takes 2.0 s and 1.8 GB beyond defining it: 0.16 s
  to read, 0.65 s for the link, 1.2 s to check the nodes' order. One
  function of 1,100 `let`s of two operations each takes 3.5 s, and of 4,400
  takes 19 s (1.4 s to read): four times the size, five and a half times
  as long, wherever the variables were bound. Lean's own elaboration of so
  long a function grows faster (0.9 s, then 10 s).

### Generated Files

Never hand-edit a file that says "Generated ... Do not edit": the example's
`Consts.lean`, `Artifact.lean`, `LoopArtifact.lean`, `consts.rs` and the
`*Tamper.lean` files. Change the generator (`Adder.Gen`, or the example
crate's `consts`) and rerun `make regen`, `make tamper` or `make consts`. Commit a derived file only when `make check` reads it and rebuilding it is
slow: the bytecode, the witness and what the cost model says of the code
(`<name>.gas`) under `examples/*/artifacts/` (three minutes of
search) and the generated Lean files. Everything else derived, the exported
graph included, goes under `examples/*/out/`, which git ignores. `Cargo.lock`
is committed: it pins revm, and the gas figures depend on it.

### Yul `verbatim`

These rules bind the inlined form only. A deployed contract has its own
memory, may revert, and may use absolute jump targets.

A fragment takes its inputs on the stack, first argument on top, and leaves
its outputs in their place, last output on top. Inside a fragment:

- no `REVERT` or `RETURN`: report failure as an output and let the
  surrounding Yul revert;
- no absolute jump targets, because solc may move or duplicate the block;
  compute targets from `PC`;
- touch no stack slot below the inputs.

`verbatim` exists only in standalone Yul. Solidity inline assembly rejects it,
so a Solidity contract either calls a wrapper contract or is built through
`solc --ir`, `adder inline`, then `adder yul`.

solc 0.8.34 inlines a function whose body is one `verbatim` into every call
site, so a fragment called from four places is emitted four times. Check the
copy count and the contract size whenever a fragment has more than one caller.

## Testing

- An artifact is done when three things hold: the Lean theorem builds, the
  tampered copies are refused (`make tamper`), and the EVM run agrees with
  the baseline on 5,000 inputs (`make diff`), called directly and from a
  Solidity contract.
- After a change to `src/`, rerun `regen` and compare gas and size with the
  previous artifact. An optimizer change that is not meant to change the
  output must reproduce it byte for byte.
- Where random words cannot reach a path (a point on a curve, say), the
  example's crate writes inputs of each kind with the answer expected, and
  `evmrun diff` runs them first (`in:<file>`). `cap:` keeps an input small
  and `bits:` gives it every size in turn.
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
- Gas figures come from `evmrun` (revm, Osaka) and are execution gas, without
  the transaction's intrinsic cost. The baseline is solc 0.8.34, via-IR, 500
  runs, and `adder` takes the same number as `--runs` (500 unless given): a
  byte of code costs 200 gas once, spread over that many calls. The cost model in `codegen.rs` must agree with the measured gas; when
  it does not, the model is wrong.
- That agreement is checked: `adder lean` writes `<name>.gas` beside each
  code, `gas <n>` for the costlier path with one turn of each loop and
  `turn <offset> <n>` for each loop whose count is an input (the JUMPI
  that ends a turn, and a turn's gas), and each example's `make cost`,
  part of its `check`, runs `evmrun cost` on the inputs of its `diff`:
  the dearest call that returns, counted as one turn of each loop, must
  cost exactly the first, and every turn after a call's first exactly
  the second. A loop's first turn in a call is not compared alone, since
  it may pay for memory. Where no call of `diff` takes the costlier
  path the target names one that does; where none can be made to, as
  for the leanSPHINCS verifier, whose costlier path has three steps left
  in every chain of every layer, there is no such check. Not compared: the other ways through (a revert, the cheaper
  side of a branch), which `Structured::paths` prices and the report
  prints; a contract of several functions, which has no such file; and
  an EXP, priced at an exponent of one byte (`ints` is run on exponents
  below 256). It found one error when it was added: a kernel that
  returns nothing ends in two PUSH0, 4 gas, and was priced at 5.
- Put EVM-level tests that need several contracts in Rust against the
  `evmrun` library, not in shell.
- Write tests as Arrange, Act, Assert.

## Reporting

- Reply in Korean, with technical terms left in English. Code, comments,
  commit messages and PR text are in English.
- Separate what was measured or verified from what is estimated, and say
  which commands produced a number.
- State what a proof does not cover whenever a result is reported as proved.

## Commits and PRs

- Start the subject with a capitalized imperative verb. No `feat:` or other
  prefix.
- No `Co-Authored-By` line, and no mention of AI tools in commits or PRs.
- Commit at the end of each stage of work without asking, once `make check`
  passes. Push, and open or edit a PR, only when asked.
- The repository is private, and `examples/poseidon2/baseline/` holds a copy
  of `Poseidon2T4.sol` from privacy-boost-backend (Apache-2.0, Sunnyside
  Labs), as `examples/babyjubjub/baseline/` does of `LibBabyJubJub.sol`;
  `examples/poseidon2/baseline/deployed/` the code deployed for the Huff
  contract of zemse/poseidon2-evm (MIT);
  `examples/poseidon/baseline/` holds `PoseidonT3.sol`
  from poseidon-solidity (MIT) and the code deployed from it;
  `examples/merkle/baseline/` holds `MerkleProofLib.sol` from Solady (MIT)
  and `MerkleProof.sol` and `Hashes.sol` from OpenZeppelin Contracts
  (MIT); `examples/algebra/baseline/src/whir/` holds three field
  libraries from sol-whir-p3 (MIT); `examples/starknet/baseline/` holds
  `PedersenHashPointsXColumn.sol` (Apache-2.0, StarkWare) as verified at
  its mainnet address, and the code deployed there;
  `examples/sphincs/baseline/` holds `LeanSphincsLayeredAsm.sol`, its
  interface and its known answers, and `tests/hash/baseline/` statements
  of it in `Pieces.sol` (MIT, Nicolas Consigny); `examples/sphincs/spec/EthLib/` holds 18
  modules of EthLib (CC0). Ask before
  anything that would make them public.

## Code Style

- Keep comments short and wrap near 80 columns. Give the reason for a design
  once, in the place that owns it, not at every use.
- Start each module with a doc comment saying what it does and what it does
  not: `//!` in Rust, `/- ... -/` in Lean.
- Follow the patterns already in a file before adding a new one.
- Rust: `adder` depends on `ruint` and `serde_json` (for solc's standard
  JSON), `evmrun` on `revm`. Add a dependency only when asked.
- Lean: state each final theorem in a `Statements.lean` that says what a
  reader has to review. A kernel that requires something is stated with
  `Runs` and `outcome`, one that does not with `Returns` and `denote`.
