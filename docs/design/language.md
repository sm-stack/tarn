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
