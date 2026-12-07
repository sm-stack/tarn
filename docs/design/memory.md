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
