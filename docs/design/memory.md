# Memory and byte ranges

[Machine](../../formal/Tarn/Machine.lean), like the checker's
[Evm](../../formal/Tarn/Evm.lean), models memory as bytes, initially zero.
MLOAD reads a big-endian word and MSTORE writes 32 bytes.
MSTORE8 changes only the low byte at the requested destination.
A byte offset need not be word-aligned.

The machine, the checker's memory facts and a source array have
different roles. Only the machine supplies the bytes a hash, return
or revert observes. The proof relates those bytes to source values.

## Tagged writes

Memory is followed as the writes made, the latest first (`Seg`): which
bytes of which tagged word lie where. A read finds the latest write that
reaches its bytes, so a word stored over part of another hides that part
and leaves the rest. A write at an offset that a bit chooses is remembered
as two, one for each value of the bit, and what reads such memory is
checked once for each value.

A partially overwritten word is a useful test. Store a word at zero,
then overwrite its last byte at offset 31. The first 31 bytes retain
their old tags. A proof that loads the whole original word would be
wrong unless it can also account for the new byte.
Fully shadowed writes can be removed.

| Place | Information needed to use it |
| --- | --- |
| Literal | The exact offset and length |
| `Place.when` | Which value the controlling bit takes |
| `Place.past` | The base parameter and displacement |
| `Place.gone` | The range whose previous contents are hidden |

`byteTag` and `wordTag` recover available information.
An unresolved conditional write can invalidate a read without
establishing the replacement value. A parameter with a known minimum
can leave reads below that minimum unaffected.

## Forgetting a write

`MemOk` relates what the checker can find to machine memory.
It allows forgetting facts, subject to an important restriction.
Removing an entry must never expose a stale value underneath it.

- `memSub` checks the facts a smaller memory view retains.
- `memOk_sub` transports validity to that view.
- At a join, retain facts established on both paths.
- Across a call, mask every range the callee can overwrite.
- Across a loop, keep only facts justified by the invariant or by
  preservation outside the write region.

## Stores, copies and hashes

A cut of a word starts at its most significant end.
`checkParts` checks the cuts in the requested order.
A store can temporarily overwrite a neighboring cut if another store
repairs it before an observation.

For a location selected by a bit, `isBit` establishes the two cases.
`evalAt` evaluates the address under a selected case.
`armOf` interprets a choice under that same assumption.
This lets one branchless sequence implement two possible hash orders.

For example, place the candidate words at offsets 0 and 32.
A store at `32 * b` overwrites one candidate.
The two resulting pairs follow by considering `b = 0` and `b = 1`.
Changing the shift or weakening the mask can affect unrelated memory.
See [the Merkle example](../../tests/fixtures/legacy/merkle).

For a copy from calldata, check both the source offset and byte count.
For an overlapping memory copy, account for the original source bytes.
A word-level equality cannot justify reading a different partial range.

A hash of an array's whole words reads them in place, by one of four
instruction sequences that are each checked as a block:

- the whole array: its base and its size in bytes;
- the first `count` entries, clamped to the length (`Proof/PrefixHash.lean`);
- at most `count` entries from entry `start` on, both clamped
  (`WindowHash.program`), for any two words;
- the same with no clamp (`WindowHash.direct`), where a certificate shows
  `start + count` to be at most the length (`BH` in the facts, checked by
  `owesLe`).

A window past the end is empty. Its address may then wrap, which is sound
because a hash of no bytes reads none. Entries narrower than 32 bytes are
packed into scratch first. No rule reads that by itself, for a window or a
whole array, and the generator says so.

## Write footprints

The checker follows memory as the writes made, the latest first, and an
instruction adds writes before removing those fully shadowed. Machine
memory changes only where the writes added reach (`rawStep_grew`). So a
stretch of code whose added writes all lie in some region of memory leaves
every byte outside that region as it was (`Kept`).

That is what a function's code is checked for: the region it may write is
part of what is said of it (`FnCode`, in `Call.lean`), and a call leaves the
caller's memory outside that region. The rules here are those of
`Sound.lean` and `Loop.lean` for a set of machines that goes back a step
only where the step keeps memory outside the region (`BackIn`).

A region is stretches at literal offsets and stretches past a parameter
(`Span`): where a function writes what it was given an address for. The
second are offsets only once the parameters are (`spanAt`).

[Aside](../../formal/Tarn/Proof/Aside.lean) keeps facts over a stretch
that cannot write their bytes. A caller can set aside a hash prefix
while a loop computes later inputs. A changing value used by the next
turn belongs in loop state.

## Array regions

A region is words of memory from an address the code computes. Where it
starts and how many words it is are no nodes of the kernel: they are
`Env.base` and `Env.cap`, which no node reads, the same in every body's
view. Region j + 1 starts where region j ends. What is promised of a
region is said of the latest write to it that the checker remembers
(`regionAt`): its words are the entries of the array node its tag names,
as many as the region has (`RegsOk`).

A state with regions is `AState`: what `StateOk` says, and that. The
rules of `Sound.lean` keep it, since none of them adds a region's write
and memory changes only where the writes they add reach (`rawStep_grew`).

[ArrLoop](../../formal/Tarn/Proof/ArrLoop.lean) changes the interpretation of
live regions at control boundaries.

A body's view has its own parameters and the regions of the view around
it (`withRegs`): where a region starts and how many words it is does not
change from view to view. Going into a loop, from one turn to the next,
out of a loop, into a function laid where it is called and out of it are
each a state read in another view (`stateView`, over `view_ok` of
`Region.lean`): a slot of the stack against a slot, a region's array
against an array.

`floop_layout` allows a layout per state and countdown. Its caller must
prove the next complete machine state in that layout. The current
generator uses the constant-layout specialization `floop_leaves`.

`aloop_leaves` is `loop_leaves` of `Loop.lean` for such a state: a turn
may require and may leave, and what the kernel's `turns` end in is what
the exit's state is read with.

## Removing an index check

A dynamic access can retain a runtime test.
Eliminating it requires a certificate of the index bound.

A segment checked by `fsegOk` (`Check.lean`) is given pairs of an index
node and an array node, and reads or writes the entry with no test of
the index. `fseg_to` is its rule, and asks that each index is below its
array's length (`Within`).

That is owed from bounds. A bound is `l ≤ r`, each side a sum of
quantities with coefficients and a constant, a quantity being a node, a
literal, an array's length or a value the view around a body fixes
(`ghost`); or it says of a node that it is zero or not. Bounds come from
what holds where the segment starts (`hyps`), from the tests the path
passed (`K`), from the counter of the turn (`ctr`) and from what a node
is (`Why`): a number, a difference or a sum that does not wrap, a
product by a number, a shift right, an AND with a literal, a choice whose test a bound settles,
the length of a literal array or one made with a node or as long as another. The
optimizer (`src/bounds.rs`) names them one by one, and a
bound owed is then shown as a sum of bounds known, each times a number
(`follows`): nothing is searched for.

A literal that an array is at least as long as is guessed where a loop or
a function takes the array (`length_floors`). It can come from the
allocation, from another array known to be no longer, or from a test of
`size`. A function that several places call gets the least of what they
have. A search with all of these runs only where it could tell a unit
something new, and is kept only if it pays for an access more. The length
of a choice between two unrelated arrays has no rule in the checker, so
such an array keeps its tests.

Use the actual array length, even when the allocation reserves extra
capacity. A size preserved across an update can support another access.
An arithmetic step that can wrap needs evidence before a natural-number
inequality can be reused.

## Returned storage

[HeapCall](../../formal/Tarn/Proof/HeapCall.lean) stages length-prefixed arrays.
A caller can need an old value after a helper returns a new one.
Track the incoming cursor, the saved ranges, the returned length and
which values remain live before deciding that storage can be reused.

[ArrayJoin](../../formal/Tarn/Surface/ArrayJoin.lean) selects the payload count
before reserving space. The selected source must use the same test.
Exercise unequal lengths and a zero-length side.

## Arrays that share memory

An array may be in the memory of another. A loop that takes no turn leaves
the array it took, and a function may return its argument. The layout gives
each array the set of stores it may be in (`arrays::analysis`). A pointer
choice has the stores of both sides. A new array, a copied choice and a
snapshot have one of their own. A write ends every other array whose set
meets that of the one written. A later read of such an array is refused as
"written in place", and the build tries again with snapshots
(`simplify::detach`). A layout accepted without them has no extra copy.

A function's result names the memory from the call on, so a proof cannot
read the argument there by its old name. If both are used and one is
written, the call is given a copy.

`verify_ir::heap` replays the finished memory graph over abstract regions
and ends the build, in any mode, at a read that a write has reached. It
shares no code with the layout. It does not cover scratch space, the copies that pack a
loop's frame, or a choice between an array and its own update.

`GenArr` proves few loops whose turn leaves a new array, such as
`compact` of `tests/array`. `tarn verify` refuses the others, also with
nothing shared. An array `if` whose side is made in place is read as such
a loop ([chosen](../../tests/fixtures/control-arrays/chosen/src/Main.lean)).

## Response buffers

A response can copy a dynamic slice after writing a fixed ABI head.
[DynamicReturnDef](../../formal/Tarn/DynamicReturnDef.lean) uses byte length
`n % 2^248` before copying and padding each calldata slice.
An oversized input wraps. Bound the length separately when wraparound
would violate the intended contract.

[CountedReturn](../../formal/Tarn/Proof/CountedReturn.lean) uses a count in
a fixed set of slots. Check the invalid-count behavior as well as the
largest permitted result. Output bytes, padding and error data all
matter to the caller.

## External tables

An external ROM is code at a separate address.
EXTCODECOPY reads a range into ordinary memory. The theorem requires
the specified code at that address. An inline CODECOPY instead reads
the current runtime. Check the data offset, including the ROM's leading
STOP byte. See [packaging](packaging.md).
