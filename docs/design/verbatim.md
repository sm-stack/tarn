# Yul `verbatim`

The inlined form of an output: when it is chosen, the rules a fragment
keeps, and a design for a fragment with a proof, measured by hand and
not built.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## The decision

- Inlining into a Solidity contract through Yul `verbatim` is the opt-in
  form, for functions too small to pay for a call (measured on Poseidon2
  `hash2`: about 430 gas per warm call, about 2,900 on the first call of a
  transaction).

## Fragments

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

## What the form does today, and refuses

Read and run on 2026-12-07, nothing changed. `adder fragment` lays out
a kernel of field arithmetic in a straight line (`emit_fragment`, the
flat emitter): its inputs on the stack, no memory, no jump. The Rust
check passes it (`lift_fragment`); no Lean theorem is about it.
`adder inline` puts the bytes in the place of one function's body in
the IR `solc --ir` writes, and `adder yul` runs solc on that. Asked
for other kernels, `adder fragment` says:

| Kernel | Answer |
|---|---|
| field arithmetic in a line (`hash2`) | 6,396 B, check PASS |
| one that reads a calldata word as a word (`computeAddress`, a chain of hashes) | laid out with CALLDATALOAD, then refused by the check: "opcode 0x35 at pc 2 is not allowed in a fragment" |
| one with a requirement (`pickPair`, the tick, `expWad`) | "this kernel has requirements, which only `adder lean` compiles" |
| one with a loop or a function (`pow`, `twoPowersPlain`) | a panic in `lower.rs`: the bodies are not passed |
| one that branches (`pick`) | "no way to leave exactly the outputs on the stack" |
| a hash's memory | not reached: every kernel that hashes reads words |

`adder inline` counts braces in the IR's comments too: a function whose
body holds inline assembly has `/// @src ... "assembly { ..."` above it
and the body is cut in the wrong place, which solc then refuses. The
IR of the two OpenZeppelin functions needed its comment lines removed
first. Not fixed.

## A fragment with a proof: the design, not built

Decided on 2026-12-07: measured, and not to be built. Three reasons.
Against a library solc inlines, the fragments made by hand differ from
it by 1 to 5 in a hundred (below). The user's contract is then built
from Yul, not from its Solidity source. And the statement covers the
fragment alone: the rest of the contract, and how the fragment is
reached and left, stay solc's. The tool's place is the function large
enough that the price of a call is lost in it; the default form, a
contract of its own, is the one that is worked on. What follows is
kept as the record of what was measured and of the design that was
weighed. `adder inline`'s counting of braces in comments (above) is
left as it is.

- What a fragment is. A function's code already has the statement
  wanted, `fn<i>_returns` (`calls.md`): entered with the arguments over
  anything, it comes to the return address with the results over the
  same, and memory is as it was outside a region. A fragment is that
  with the return address fixed at its own end and not on the stack:
  the code falls out of its last byte where a function ends in a JUMP.
  So the statement has the shape of `FnCode` with `ρ` the offset after
  the fragment and `e` the offset it starts at, for every `below` and
  every memory, of every set of machines closed backwards under a step.
  A kernel that is one function of words, its arguments its parameters,
  is what is laid out; a calldata word, the data's length and the value
  sent are refused in one, since an internal function's arguments are
  no call's data.
- Jumps. The rule above says targets come from PC. The model has no PC
  instruction (`Evm.lean`, which would have to change), and a jump by
  PC costs 5 gas more than a PUSH2 (PC and ADD). The tick takes 20 JUMPIs
  and up to 20 JUMPs a call: that is 100 to 200 gas on a function whose
  whole lead over the inlined library is 54 (below). So the design
  departs from that rule: the targets
  stay absolute and the fragment is laid out for the offset solc gives
  it: laid out for 0, compiled, found, laid out again for where it was
  found, compiled again. Its length does not change with the offset (a
  target is a PUSH2 either way), and both trials below landed at the
  same offset the second time (56 and 68). The statement is then about
  the contract's final code, not about the fragment in any code: the
  code is the `code` of the artifact file, and the fragment's offset a
  number in it.
- What solc may do to it. solc's documentation of `verbatim` (0.8.34,
  read on 2026-12-07) says the optimizer does not analyze it, assumes
  it "modifies all aspects of state", "will not split it but might
  move, duplicate or combine it with identical verbatim bytecode
  blocks", and that the bytecode "cannot make any assumptions about
  the surrounding bytecode". An absolute target is such an assumption:
  the form is outside what solc documents, and what makes it right is
  not solc's word but the statement being about the final code. A copy
  at a second offset with absolute targets jumps into the first copy
  and comes out of the first copy's end: wrong. So after the last
  compile the tool counts the fragment in the final code and refuses
  any number but one, and a solc that moves it differently is refused
  the same way. A fragment with a jump therefore has one caller; one
  without a jump may have several (above: solc 0.8.34 copies a
  function that is one `verbatim` into every call).
- The table of instructions. `tableOk` decodes the code from offset 0
  with the model's decoder, and solc's code before the fragment holds
  instructions the model does not have (SLOAD, CALL, LOG). `jumpdests`
  in `Evm.lean` needs only each instruction's length, so no trusted
  file changes: the checker needs a second table check that reads the
  bytes before the fragment by length alone and the fragment's own in
  full, and the proof that a JUMPDEST the table shows in the fragment
  is one `isDest` allows. This is the part with no near neighbour in
  the library.
- Memory. A function's region today is at fixed offsets from 0, which
  in a Solidity contract are the scratch space (0x00 to 0x3f), the
  free memory pointer (0x40) and the zero slot (0x60). Two ways, both
  measured below. The fragment takes the free memory pointer as one
  more argument (`mload(64)` in the Yul) and writes from there on: the
  region is a span at an argument, which `FnCode` has for results
  written at an address (`spanAt`, `δ`). Or it writes at fixed offsets
  below 0x60 and puts the pointer back before it ends: the statement
  then says the word at 0x40 is the argument given, and that the Yul
  gives `mload(64)` is read in the Yul. The second is cheaper (22 and
  16 gas on the two functions below).
- A revert. solc's documentation: "reverting or returning from the
  block is not allowed". So the rule above stands: the fragment always
  comes to its end, and leaves one more result, 0 where every
  requirement holds and else the number of the first that does not;
  the Yul reverts with that requirement's bytes. The statement gives
  the kernel's outcome from the results: the outputs where the number
  is 0, the revert with the bytes of that requirement where it is not
  (`FailsAt` says which is first). After a requirement that fails the
  fragment goes to its end without computing the rest. The Yul's
  lines, one test and the bytes of each error, are read. The trials
  below left the REVERT inside, which the EVM runs and solc's
  documentation does not allow: with the result and the Yul's test a
  call that passes pays about 16 gas more a requirement (ISZERO, a
  PUSH and a JUMPI; estimated, one requirement in each trial).
- What a result is to Solidity. The statement is about words. A
  Solidity type narrower than a word (an `address`, an `int24`) is
  taken as clean by the code after the call. That the function's
  result is within the type is a theorem about the Lean function, to
  state beside the final one; solc's IR cleans a result again where it
  encodes it (seen in the trace: a second `PUSH20 AND`), not where it
  uses it.

## What the statement would not cover

What is then trusted beyond the three files, as a list:

1. solc's translation of everything outside the fragment, as for any
   Solidity contract, and of the call of `verbatim` itself: that the
   code reaches the fragment's first byte with the arguments on the
   stack, the first on top, and reads the results after its last byte
   as the Yul names them.
2. That nothing else enters the fragment: no jump from solc's code to
   a JUMPDEST inside it. solc gives no such jump; the statement, which
   starts at the fragment's first byte, says nothing of one.
3. The Yul around it, a few lines to read: which arguments are given
   (the free memory pointer among them), what is done with a result
   that says a requirement failed, the names in the order of the
   results.
4. Solidity's memory conventions: that scratch space and memory from
   the free pointer on may be written by code that does not move the
   pointer. The statement says which bytes are written; that those are
   bytes the rest of the contract does not rely on is this convention,
   and solc's own reserve of memory where the stack is too deep lies
   below the pointer (`memoryguard`: "the Yul optimizer promises to
   only use the memory range `[size, ptr)`").
5. That the bytes solc placed are the bytes proved, and once: not
   trusted, if the statement is about the final code and the tool
   counts the copies. Trusted, if the statement were about the
   fragment in any code.
6. The hash, as for a contract (`Chain`).
7. Gas, as always: no statement is about it.

## The steps a user takes

1. The function in Lean, `plain_kernel`, the graph.
2. The Solidity contract with the function as an `internal` one of the
   same signature and any body, and `solc --ir`.
3. `adder` lays the fragment out, `adder inline` puts it in the IR,
   `adder yul` compiles; twice, for the offset. The tool then checks
   the place and the count.
4. `Gen` writes the artifact file about the final code.

Solidity inline assembly refuses `verbatim`, so no `.sol` file holds
the fragment: the contract deployed is not what `forge build` or
`solc` makes of the Solidity source, and a source verified on an
explorer is the Yul, not the Solidity. Other ways, none of which
removes that: the contract of its own behind a call (the default,
2,600 gas on the first call of a transaction and 100 after, plus the
encoding); the same code as the deployed code of a Solidity `library`
with external functions (a DELEGATECALL, the same price); the whole
contract kept as a Yul object, which is the IR route with the IR
edited by hand. Whether `forge` builds the edited IR kept as a `.yul`
file was not tried.

## Measured: the four functions held out, as fragments made by hand

Each library function behind its external function (`testing.md`),
through `solc --ir` and `adder yul`: that route gives the library the
code and gas `forge` gives it (146, 92, 465 and 1,024 B; 306, 257, 525
and 1,123), so the two columns differ only in the function's body.
5,000 inputs or the trial's own files agree in each row.

| Function | Library inlined | Fragment inlined | The fragment |
|---|---|---|---|
| `computeAddress` | 306, 146 B | 324, 175 B | written by hand, 46 B: at the free pointer given as a fourth argument |
| | | 302, 171 B | by hand, 43 B: at 0x00 to 0x5f, the pointer put back |
| `toTypedDataHash` | 257, 92 B | 260, 94 B | by hand, 22 B, at the pointer given |
| | | 244, 92 B | by hand, 20 B, the pointer put back |
| `expWad`, the main path | 525, 465 B | 506, 454 B | the compiled code (below) |
| `expWad`, zero | 209 | 234 | |
| `expWad`, overflow | 211 | 172 | |
| the tick, mean in range | 1,123, 1,024 B | 1,069, 943 B | the compiled code (below) |
| the tick, 0 | 804 | 1,030 | |
| the tick, 524287 | 1,437 | 1,103 | |
| the tick, 887272 | 1,196 | 1,081 | |
| the tick, `T()` | 246 | 245 | |

- The two with a hash were written by hand, since no build makes a
  fragment that hashes: they show what the form can reach, not what
  the optimizer lays out. solc folds the library's own assembly into
  what is around it (the free pointer is the constant 0x80 there, and
  the mask of the address is made once); around a `verbatim` it loads
  the pointer, cleans the result again and loads the pointer again.
- `expWad` and the tick are the contract's code as `adder lean` made
  it, changed by a script: every jump's target moved by the offset,
  and the RETURN cut (the tick) or made a jump to a JUMPDEST at the
  end (`expWad`, 12 gas a fragment laid out for the purpose would not
  pay). The fragment takes no argument and reads the call's data
  itself, which is right only because the entry's arguments are the
  call's: a real fragment reads its argument with a DUP (3 gas) where
  this one pays 6, and keeps it on the stack. Its REVERT is inside,
  which solc's documentation does not allow (above): about 16 gas more
  on a call that passes, estimated.
- Read: against a library that solc inlines, the form gains 1 to 5 in
  a hundred on the common path of each of the four (4, 13, 19 and 54
  gas), and two paths get dearer, as they are in the contract's code
  (`expWad` at zero, the tick at 0). What the form removes is the call:
  3,259, 3,115, 3,356 and 3,956 on a first call from Solidity become
  302, 244, 506 and 1,069.

## Stages and sizes, estimated

Counted from the neighbours named, nothing built:

1. A kernel that is one function, laid out to fall out of its end,
   for a given offset; the place and the count checked; `yul.rs`
   reading comments, giving the pointer, naming several results:
   `structured.rs` 80 to 120 lines (a function's layout is there),
   `main.rs` and `yul.rs` 100.
2. The statement and its proof: `FnCode` without a return address in
   `Call.lean` (40, beside `FnCode`'s 13 and `call_to`), the table
   check over code the model does not decode (25 in `Check.lean`, 80
   in `Sound.lean`), `Gen` (80 to 120, beside what writes
   `fn<i>_returns`).
3. A hash's memory in a fragment: at the pointer given (100 to 200,
   the optimizer and the checker's span at an argument) or at fixed
   offsets with the pointer put back (30 more in the statement).
4. Requirements: the result that numbers the first to fail, the
   statement of the outcome from it, the Yul that reverts (80 to 150,
   `Gen` and beside `FailsAt`).

About 500 to 800 lines in four stages, none of them in `Lang.lean`,
`Plain.lean` or `Evm.lean`.
