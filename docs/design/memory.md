# Memory and the rules on its bytes

The model's memory, how the checker follows it as the writes made, what a
state may forget, and the rules for a store, a copy and a hash of bytes of
words. Memory across a call is in `calls.md`.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## The model's memory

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

## Memory as the writes made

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

## What tagged memory promises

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

## Stores, copies and hashes of bytes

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

## A word stored at the place a bit chooses, for a hash of whole words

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

## Memory a kernel writes

Evaluated on 2026-12-07; nothing is built, and what goes into
`Lang.lean` is not decided here. Of the ten functions looked at for
holding out (`testing.md`), three stop outright at memory their code
writes and a fourth in one of its forms:

| | What its code keeps in memory | Read and written how |
|---|---|---|
| H, SHA-1 | the schedule (a window of 16 words is enough) and a state of five | a round reads four words of the window at places that move with the round and writes one |
| I, `processMultiProof` | the hashes made so far | turn i writes entry i; a turn reads two entries at places that flags move; the length is the call's |
| J, the NTT | 512 coefficients | a turn reads two at places it computes and writes both back |
| D as FCL has it | a table of points made before the loop | a turn reads one at a place made of bits of the scalar; no turn writes |

Three shapes, from the least to the most.

**1. A choice among values by a number.** A node `sel (args : List Nat)
(x : Nat)`: the value of the node of `args` that the value of `x`
counts to, and 0 where there is none (`nth (args.map (nth vals)) (nth
vals x)`). Nothing is written: it is a value like `ite`.
- `Lang.lean`: the constructor and its line of `evalNode`, three lines
  to read. An ordinary function writes `l.getD i 0`.
- The code stores the values once at literal places and reads one with
  an MLOAD at a place that is a node. The checker has every piece but
  that read: the stores are `Seg.word`, and a loop's head already keeps
  words no turn writes (`memKept`). One rule, in the shape of `cstore`:
  the offset is exactly a base and the index shifted by 5, the index's
  bound is below the count, and each word of the stretch is found
  exactly as its node of `args`. `cstore` and `cstore_next` are 13 and
  61 lines; this is of that size.
- It takes D's table and nothing of H, I or J. D stays stopped by a
  branch in its loop's body and by the inverse.

**2. Words of a loop's state kept in memory, at fixed places.** No
change to the language: a state is a list of words already, and where
a component lives is the optimizer's.
- `Lang.lean`: nothing. Trusted: nothing.
- The checker: `Place.lit` is enough for where, and a load and a store
  at a literal offset are followed already. What is missing is at the
  loop: its head keeps only writes that say the same a turn later
  (`memKept`), and here a word is a component and says the next one. The
  rule for a turn has to take such words with the stack's slots: at the
  head each is the body's parameter, at the back edge what `next`
  names. `Loop.lean`'s memory is 211 lines today (`retagOk`,
  `memOk_retag`, `entry_keeps`, `loop_sound`); this is that again in
  the other direction, 150 to 250 lines of proof and about 25 of check.
- It takes a state beyond the stack's reach (H's 21 words, where a turn
  is written so that its places are fixed), and is the goal `CLAUDE.md`
  names: a value a turn computes kept in memory for the next. It takes
  nothing that is read at a place computed: not I, not J.

**3. An array in a loop's state, read and written at a number
computed.** A stretch of `len` components of the state is an array. A
body reads it with a node `wat (base len x : Nat)`: parameter `base +
i`, `i` the value of `x`, and 0 where `i` is `len` or more. A body
writes it with `puts : List (Nat × Nat × Nat × Nat)` beside `next`:
after the turn's `next`, each `(base, len, x, v)` in order makes
component `base + i` the value of `v`, and nothing where `i` is `len`
or more. Every read of a turn sees the state the turn began with.
- `Lang.lean`: the constructor and its line of `evalNode`, the field
  of `Body`, a function that applies the writes (six lines) and `turn`
  through it: about 25 lines to read, and `turn` is what every loop
  means, so every theorem about a loop is restated through it (the same
  where `puts` is empty). `Evm.lean`: nothing, MLOAD and MSTORE are
  modelled at any offset. An ordinary function would hold a list in
  its state with `getD` and `set`: `Tup`, `denTup` and `loopTup` in
  `Expr.lean` are tuples of numbers, and that is its own piece of work
  (not counted).
- The checker needs what `Place` does not have. A fact about a
  stretch: from an offset on lie `len` words, word k being parameter
  `base + k`. As `len` writes at literal places it could be said
  today, but a state would then be a list of 512 writes walked at
  each read, against the rule for what the kernel evaluates. A read
  at a place computed: the offset exactly a base and a node shifted
  by 5, the node's bound below `len`, no write to the stretch yet in
  this turn; it leaves the `wat` node. A write at a place computed:
  the same of its offset, remembered in order and hiding the stretch
  from later reads. The back edge: the writes remembered are the
  body's `puts`, in order, and then the stretch is the next state's.
  The end: word k of the stretch is component `base + k` of the loop's
  result. The start: the array's first words, by a store each, or by
  one CALLDATACOPY where they are calldata words in a row, which today
  is followed only up to 32 bytes.
- Its size, from what is there: the checker's memory is 173 lines of
  `Check.lean` and its proofs about 1,470 (849 in `Sound.lean`, 211 in
  `Loop.lean`, 286 in `Frame.lean`, 124 in `Call.lean`), written over
  several stages. The rules above are a second kind of place with its
  own read, write and loop: 80 to 120 lines of check and 400 to 700 of
  proof, with the upper check to add (`Refine.lean`: a body's facts
  with writes), `Gen.lean` and the optimizer. Counted from the sizes
  named, not from a design of the proofs.
- It takes J as one loop over the butterflies (the places and the root
  from the turns left, the roots a `pick`, the modulus the kernel's);
  I with the array's length fixed in the kernel, which is not the
  library's, whose length is the call's; H's window, with its loop
  over blocks, its padding and an array across a call still in the
  way; and D's table as an array no turn writes.

| | H | I | J | D's table | `Lang.lean` | Check and proof | New kind of place |
|---|---|---|---|---|---|---|---|
| 1. `sel` | no | no | no | yes | 3 lines | about 15 and 60 | no |
| 2. state at fixed places | the state | no | no | no | 0 | about 25 and 150 to 250 | no |
| 3. an array in the state | the window | with a fixed length | yes | yes | about 25 | 80 to 120 and 400 to 700 | yes |

The smallest first step is 2: it changes nothing that is read, and its
proof, a remembered word that a turn changes, carried round the loop, is
the part of 3 that is hardest and that 3 cannot do without. Its second
user (`Check.lean`: a rule needs two) has to be found before it is
written: a kernel under `tests/` is one, and no example's loop has a
state past the stack today.

Recommended: 3 as the form the language takes, since it alone takes the
functions that stop at this wall, built as 2 first and then the read and
the write at a place computed, with J as the function to hold it to (a
fixed length, one modulus, nothing else in its way but the table of
roots, which `pick` holds). 1 is not worth a rule of its own: with 3 a
table is an array no turn writes.

Decided on 2026-12-07: no shape is taken now, and nothing is built. The
array is the one shape that opens a function whole and that function is
J alone, while it changes what a turn means. The design stays here and
is looked at again when a second function needs it. A loop that ends
early waits on the same since 2026-12-08 (`control-flow.md`).

## Memory put aside over a loop, 2026-12-09

A loop's head keeps of memory the literal words and the words of its
state, so a value stored before a loop and read after it was forgotten
at the loop's exit. `Adder/Aside.lean`: `asideOk R a b after` says the
state after is the state the loop left with, of memory, what the state
before remembered and nothing inside `R`, the stretches the loop's
pieces may write (`gone R ++ a.mem`); `aside_in` and `aside_to` prove
it of a stretch of code that keeps memory outside `R`. No change to
`Check.lean`: the rule rests on what a call's already does
(`BackIn.kept`, `memOk_gone`). The design, the users and the mutant:
`layout.md`, "Row 0, corrected before it is built" and "Rows 0 and 2
of the plain `sphincs`: built". What it does not do: a value a turn
computes kept in memory for the next turn, which is the loop's state
and the goal above.
