# Functions, calls and results written at an address

What a function of a kernel means, the rule for a call, what a call leaves
of memory, a function that writes its results where a hash takes them, and
what is not laid out. A function read from an ordinary Lean function is in
`reader.md`.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## Loops and functions among a kernel's bodies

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

## The rule for a call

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

## Memory across a call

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

## Results written at an address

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

## Arranging a call's operands

- A call of more than four operands is arranged with no search: each
  operand in its turn, a number pushed and a value copied (`arrangements`).
  The search for a call's operands went ten moves deep, which six
  operands do not come back from. One that finds nothing in
  `CALL_LAYOUTS` layouts gives up: its arguments are out of a DUP's reach.

## A function's code as a statement of its own

- Each artifact with a function keeps the function's code as a statement
  of its own, `fn<i>_returns`, about the code alone: entered with the
  arguments and a return address that is a JUMPDEST, over anything, it
  comes to that address with the results. `fnRel<i>` says those results
  are the source's function's on related arguments. The inlined form in
  a Solidity contract is to use the first.

## A function that branches

- A function may branch: the sides meet before its one return. The
  generator proves what holds from the join first, inside the function's
  own proof (a `have`), where a kernel's join is a theorem of its own:
  `forkVal_to` and `choose_sound` are the rules, and no rule was added
  (`twoPicks` in `tests/control`).

## A call whose results lie on sides of different branches

- A call is one operation of the layout: it is made where the first of
  its results stands and leaves them all. A side of a branch is what the
  outputs reach only through one edge of its `ite`, node by node
  (`emit_with`), so two results of one call can lie on sides of two
  branches. A value and a condition chosen by one test are that: two
  `ite`s, the call's value on a side of the first and its condition on
  a side of the second. No side could then make the call. The side with
  the first result left the other result on the stack where the other
  side had nothing, and the two did not meet: `no swaps and pops reach
  the stack layout a branch or loop needs` in a function, `no stack
  arrangement within reach` in the kernel's own code.
- Since 2026-12-07 such a call is made in the innermost region that
  holds every result, and what it reads with it: before those branches,
  whichever side is then taken. Only where the place of the first
  result is not on the way to another's. A call whose first result is
  outside a branch and whose others are on a side was laid out before,
  from outside, and is laid out as it was.
- No rule is added and `Check.lean`, `Sound.lean` and `Gen.lean` are as
  they were: the code is two branches on one node, each a `forkValOk`
  and two `chooseOk`.
- The reason is a function that was held out, `computeSwapStep`
  (`testing.md`): with requirements given as results, as the last
  section says, every branch between a call and something else chooses
  two results. `pickPair` of `tests/control` is the shape at its
  smallest, in a function (`eitherOf`: a call on one side, a sum on the
  other) and in the kernel's own code (a call on each side): 146 B,
  where the tool before refuses function 1.
- Every artifact is the same bytes: the 281 files of 55 codes that
  `regen` builds, built again in scratch and compared. A first form of
  the change moved every call whose results were not all in one place,
  and changed one code: the sponge of `examples/poseidon2`, whose first
  permutation has one result outside the branch and two on a side,
  6,544 B to 6,541 and 26,502 gas to 26,497 with two permutations. That
  is a change for gas and is not in: it was not measured path by path.
- What it costs: a call is made on a path that does not read it.
  `pickPair` takes 330 gas on any words where the Solidity written for
  it takes 305, and 326 for 268 on small words (`make -C tests/control
  diff`); `getAmount1Delta` as a kernel of its own is 326 B and 1,135
  gas in the model, `mulDivRoundingUp` and `mulDiv` both on every call.
  The model's costlier path of `pickPair` is one no call takes, two
  branches on one test with opposite costlier sides: 349 for 346, and
  its cost check says `path:any`.
- Not done: one branch for every `ite` of one test, each side computing
  its values and nothing of the other's. `chooseOk` already reads each
  slot of the state where the sides meet as an `ite` on the node
  (`slotChoose` over every slot), so `Check.lean` and `Sound.lean`
  would stay. The plan's `JOIN` names one `ite` and `joinTag` gives
  that name to every slot the sides differ in: `Gen.lean`, about 20
  lines, and the optimizer, where a side is found per `ite`, about 100
  to 150 (estimated from reading `follow`'s case for a branch, and
  `fork` and `emit_with`; nothing was built).
- Not done: a branch on an argument word as it is, in the kernel's own
  code. `choose up x y` with `up` a word of the call's data is refused
  (`no stack arrangement within reach`), by the tool before and after:
  a word is loaded where its first reader is, and a branch is no
  reader that loads. In a function the word is a parameter and the
  branch is laid out. Met in a piece cut from the trial, not in a
  function held out, whose tests are all computed.

## Not laid out

- Still not laid out: a requirement in a function; a function of a
  contract of several functions. A requirement in a
  function needs a meaning in `Lang.lean` for what a call does where the
  body's requirement fails, a second way out in `FnCode` (it reverts
  with that data), the order of the caller's requirements and the
  function's (`FailsAt`), and the same in `FnRel` and in the reader.
  Until then a function gives the condition as a result and the caller
  requires it.
