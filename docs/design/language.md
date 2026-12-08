# The language: calls, hashes, the modulus, values

What a call brings, what a hash is, a kernel's modulus, products left
unreduced, and the two kinds of value. Each is part of what a theorem is
read against: see Trust Boundary in `CLAUDE.md` before changing one.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## What a call brings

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

## Hashes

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

## The modulus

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

## Products left unreduced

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

## Field elements and words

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

## `wsub` with its constant first

Changed on 2026-12-07, and a change to what is trusted: `wsub a b` of
`Plain.lean` is `(2 ^ 256 + a - b) % 2 ^ 256` where it was `(a + 2 ^ 256
- b) % 2 ^ 256`. One line, with the reason as a comment on it.

- Why. Lean's kernel takes a sum apart by the size of a literal that
  comes second (`Nat.add` recurses on its second operand), and where it
  compares a body's choice with a choice the function has already
  taken it takes the number required apart: with a `wsub` there, the
  check that ties the body to the function did not end (`reader.md`,
  "Where a choice Lean takes stands around a `wsub`"). With the constant
  first the sum stops at once.
- That it is the same number: `wsub_eq` in `PlainProps.lean`, `wsub a b
  = (a + 2 ^ 256 - b) % 2 ^ 256`, by `Nat.add_comm`. `Lang.lean` and
  `Evm.lean` keep the constant second, and `bin_eval` in `Expr.lean`,
  which ties each operation of `Plain.lean` to the kernel language's, is
  for `sub` that commutation and no longer `rfl`.
- What was checked: every Lean package built again with it; the graph
  of each kernel exported again, 96 files, each the bytes it was, so
  every code is the bytes it was; `make check`, 392 s and 2.96 GB at
  its peak.
- Reading, before and after (`/usr/bin/time lake env lean`, s, two or
  more runs each, the lowest and the highest):

  | File | Before | After |
  |---|---|---|
  | `examples/sphincs`, `Verify.lean` | 8.13 (15.9 the first, cold) | 8.10 to 8.68 |
  | `examples/poseidon`, `T3.lean` | 4.56, 4.66 | 4.58, 4.59 |
  | `examples/poseidon2`, `Sponge.lean` | 13.42, 13.66 | 13.32, 13.43 |
  | `examples/merkle`, `Verify.lean` (no `wsub`) | 3.40, 3.42 | 3.47, 3.48 |
  | `tests/control`, `Plain.lean` (three `wsub`) | 1.61, 1.62 | 1.66 to 1.71 |
  | the function that did not end (a known `if` around `.require (wsub a b)`) | no end in 20 s | 1.40 |
  | `ReadTest.lean` | 7.64, 7.83 | 10.53, 10.62, with three cases more |

  The 0.05 s of `tests/control` are also on the file with no `wsub`,
  and were not looked into further.
- `wadd` is not helped and cannot be by its definition: `wadd a c` is
  `(a + c) % 2 ^ 256` and the order of a sum is the function's. The
  same shape with `wadd a (2 ^ 255)` does not end (`ReadTest.lean`,
  `addFlag`: the reader gives up after the time allowed and says to
  write the constant first), and with `wadd (2 ^ 255) a` it is read in
  1.3 s (`addFirstFlag`). `wnot` has its constant first already.
- Looked at again on 2026-12-08, whether the reader could do more than
  stop. It stops already: `kernel_rfl` adds its equation with
  `addWithin`, as for a fold, after `adder.kernelSeconds` (120 unless
  set), and the case is in `ReadTest.lean` with one second allowed.
  What changed is the message, which named a fold and `Mod.add` and
  `fadd` alone: it now names a choice around a requirement, and `wadd
  c x`. Why no more, read from the definitions and not traced in the
  kernel: `Outcome.require v` is `if v = 0`, and where the function's
  side is still a choice Lean takes (`if up`) while the body's is the
  requirement, both heads are `ite`, their conditions differ, and the
  kernel unfolds both: for the body's it needs `v = 0` decided, so `v`
  in head normal form, and `(a + c) % 2 ^ 256` with a literal second
  is a successor 2^255 times over. With no choice around it the two
  sides are the same `Outcome.require` and are compared operand by
  operand, which is why a requirement on such a sum is read everywhere
  else (`addAsk`, in under a second). Not to be had without `Plain.lean` (`wadd`'s order, or
  `Outcome.require` so written that it is not unfolded) or a reader
  that rewrites the function it is given and proves the two the same,
  as `unrolled` does for a loop: a widening, with one case, written
  here.

## Signed operations for an ordinary function

Built on 2026-12-07, the smallest change of those below. What is
trusted changes: an ordinary function may now be written with `sdivW`,
`smodW`, `sltW` and `sarW`, and a kernel read from one that uses them
has those four, with `signed`, `isNeg` and `mag`, all in `Lang.lean`,
among what is read. Its `Statements.lean` names them (`CLAUDE.md`).
No definition was added or changed: four pairs in the reader's table
(`words`, `Read.lean`), and the sentence of `Plain.lean`'s head that
said "Not here: signed arithmetic" now says where they are.
`Lang.lean` and `Evm.lean` are as they were.

- `ReadTest.lean` holds the cases: the four read as SDIV, SMOD, SLT
  and SAR, a shift's amount first; one of known numbers computed as
  the function is read (-7 by 2 is -3); an operand that is no word
  refused.
- `expWad`, the function held out that was the reason, written again
  as an ordinary function (22 lines, statement for statement as the
  `Build` one): read in 9.6 s, and `adder lean` gives the same 386
  bytes as from `Build`, byte for byte. Its artifact file checks in
  1.5 s and the theorem states the function, `Runs cd code (expWad
  (cd 4))`, on `propext` and `Quot.sound`. Outside the repository.
- The inputs of `math`'s `ints` already hold the four to revm on every
  edge listed below: each of the least number, -1, the greatest, 0, 1,
  7 and -7 against each of those and against 255 and 256 (63 pairs,
  `EDGES` and `SHIFTS` in its Makefile), then 5,000 words, 5,000 with
  a shift below 300 and 5,000 of every size. Nothing was missing, and
  nothing was added.

As it was evaluated before, `Plain.lean` then saying "Not here: signed
arithmetic", `expWad` written with `Build` and the tick and
`computeSwapStep` reading a sign as a word's top bit (`testing.md`):

- What exists. `Lang.lean` defines `sdivW`, `smodW`, `sltW` and `sarW`
  with `isNeg`, `mag` and `signed`, 25 lines, in arithmetic on natural
  numbers with nothing of the kernel language in them. `Op.eval` and
  `Evm.lean`'s SDIV, SMOD, SLT and SAR are those same definitions, and
  `bin` in `Expr.lean` already maps the four instructions to them, so
  `bin_eval` holds by `rfl` as it stands. `Sound.lean` has their bounds
  (`sdivW_lt` and the rest).
- The smallest change: four pairs in the reader's table `words`
  (`Read.lean`, one line): `sdivW`, `smodW`, `sltW`, `sarW`. No
  definition is added anywhere, `Expr.lean` needs nothing, and no
  trusted file changes but the sentence of `Plain.lean`'s head that
  says they are not there. A function is then written with `sdivW a b`,
  and what its reader reads grows by those 25 lines of `Lang.lean`,
  named in the list of what is read of it beside `W` and `Outcome`.
  They are already read by whoever reads `Evm.lean` for a code that
  runs a signed instruction.
- The other way: `wsdiv`, `wsmod`, `wslt`, `wsar` in `Plain.lean`,
  defined a second time through integers (`Int.tdiv`, `Int.tmod`, a
  comparison, a floor division by a power of two), and four lemmas in
  `Expr.lean` that each is the `Lang.lean` one, in place of `rfl`.
  About 20 lines more to read in `Plain.lean`, and 150 to 250 lines of
  proof in Lean core without Mathlib (estimated from `sdivW_lt` to
  `sarW_lt`, 25 lines for bounds alone; division and powers of two are
  not `omega`'s). It buys a second definition to hold the first to. It
  does not tie either to the EVM: both would still be checked against
  revm by runs only.
- Not there at all: SIGNEXTEND and SGT. SGT is SLT with its operands
  exchanged, at no cost. SIGNEXTEND is a line in `Op`, `Op.arity`,
  `Op.eval`, `instrOf` and `Evm.lean` and a case in `execI_op` and
  `Op.eval_lt` (above): two trusted files. No held-out function needed
  it: a narrow signed type arrives as a word with its sign spread.
- Inputs to hold the definitions to revm, whichever way: the pairs
  that `math`'s `ints` runs today on the edges of the signed range,
  and as a function of its own: SDIV of -2^255 by -1 (the quotient
  that does not fit: -2^255), by 0, of each sign by each; SMOD with
  each sign of each operand (the sign of the first), by 0, of -2^255
  by -1; SLT across the signs, of equal words, of -2^255 and 2^255-1;
  SAR by 0, 1, 255, 256 and more of a word of each sign. `expWad`'s
  runs (5,000 a file, six files, `testing.md`) hold SDIV, SAR and SLT
  already on its own values.
- Recommended, and what was built: the table. It adds nothing to trust
  that is not read today. `math`'s `ints` could be rewritten as an
  ordinary function and is not: it is the `Build` user of the same
  nodes.
