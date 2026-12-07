# A kernel read from an ordinary Lean function

`plain_kernel` and what it reads: the arithmetic of `Plain.lean`, loops
(`iterate`), a loop taken several turns at a time, functions
(`@[plain_fn]`), and a choice between outcomes.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

## The function and its body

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

## Loops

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

## Several turns at a time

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
  `tests/hash`, all kept four turns at a time when this was measured
  (the tree loop is kept as written since a hash's stores are made as
  its values are, 172 B and 131, 348, 776, 990, 3,558, 6,982:
  `layout.md`). Measured, gas at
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

## Functions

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

## A choice between outcomes

Built on 2026-12-07 (`Read.lean`, `Expr.lean`; no trusted file changes).
The reason is a function written as its library is: a helper that
requires, called on one side of an `if` (`testing.md`, `computeSwapStep`).

- What is read: `if t = 0 then B else A` and `if t ≠ 0 then A else B`
  where the two sides are `Outcome`s and `t` is a number written with the
  operations of `Plain.lean`. A side asks (`.require`), ends in
  `.returns`, or chooses again. Where `t` is known as the function is
  read, Lean takes the side and nothing of this is used.
- The body: `Prog.choice ne t a b`, the last thing of a body. A side of
  it holds only its requirements and what it returns. A binding, a loop
  or a call met while a side is read joins the body before the choice:
  each computes a number and cannot fail, so where it stands changes
  nothing the function says, and the optimizer places it by who reads it.
- Its meaning is the function's own `if`: `Prog.out` of a choice is
  `if t = 0 then b.out else a.out` (`ne` says which of the two forms was
  written, since Lean's kernel does not take one for the other with `t`
  not known). So `f.link` is by unfolding alone as before, and a reading
  with the sides exchanged, a requirement on the wrong side, two of a
  side out of order or other bytes is refused there, by Lean's kernel.
- Its nodes: the kernel language has no choice between outcomes. A
  kernel's requirements are one list, and the first whose node is zero
  reverts with its data (`outcomeOf` in `Lang.lean`). `Prog.comp` writes
  a choice as that list: each requirement `c` of `a`, in `a`'s order, as
  `ite t c 1`, then each of `b`, in `b`'s order, as `ite t 1 c`
  (`guard`, `Prog.sideAsks`), and what is returned as `ite t x y` of the
  two sides' results, pair by pair (`Prog.sideOuts`). A choice inside a
  side is guarded by both tests.
- Where the order and the data are proved the function's: `asks_side` in
  `Expr.lean`, by induction on a side. On the side taken a guarded
  requirement is the requirement, on the other it is 1 and never fails:
  so the first of the list to fail is the first to fail on the side
  taken, with its bytes, and with none failing the `ite`s return that
  side's results (`sideOuts_den`). That `a`'s requirements stand before
  `b`'s in the list is seen by no call, since one side's are all 1.
  `compAsked_ok` says the nodes compute the list, the two make the case
  of a choice in `Prog.comp_ok`, and `outcome_plain` states it of the
  whole body, as for any other.
- Refused still, each with a case in `ReadTest.lean`: sides that return
  different numbers of results; a choice by anything but a number
  against zero (`if a < b`: write `if wlt a b ≠ 0`); and a `match` on a
  number not known, as before.
- A choice by what Lean knows as it reads (a flag a caller passes as a
  constant) is no choice: Lean takes the side, as before, whatever the
  `if` is written with (`choiceFlag` in `ReadTest.lean`; the first
  form of this change refused a `Bool` there).
- Found on the way, and older than the choice: where a choice Lean
  takes is written with `if` and stands around a requirement or a
  choice whose number is a `wsub`, Lean's kernel does not finish
  `f.link` (120 s). It compares the function's `if`, known, with the
  body's, not known, unfolds both, and works out the number the second
  tests, `a + 2^256 - b` down from the constant. A requirement alone
  under such an `if` does it too, with nothing of this change in the
  function. Written with `match` on a `Bool` the same function is tied
  in a second. Not fixed: the cause is in how the kernel compares, and
  `wsub` is `Plain.lean`'s.
- A choice is the last thing of a body. Where both sides go on with the
  same rest of the function (a helper that chooses, then calls what
  follows it), the rest is read once a side: n such choices in a row are
  2^n ends, each written out. Joining the sides before the rest is not
  built.
- Measured on `sideAsk` of `tests/control` (one side divides by the
  helper that requires, the other requires with an error): 95 B and 169
  gas on the costlier path by the model, which every call met; 5,000
  calls of any words agree with Solidity's (119 B; mean gas 145 for
  225, 2,471 reverting), and 5,000 of numbers 0 to 3 (143 for 225, 966
  reverting). The proof file checks in 1.4 s.
- What the form costs, read from that code and not measured apart: the
  test is branched on once for each requirement of a side and once for
  the result, three JUMPIs on one word here, and the side not taken
  pushes its 1 and jumps to the test of it. One branch for all the
  choices of one test is `layout.md`'s, not built.
- `make check` with it: 769 s and 2.85 GB (649 s of user time), every
  Lean file rebuilt since `Read.lean` is under all of them; the same
  whole rebuild for the signed operations was 700 s of user time and
  2.93 GB, and after a choice by what is known was left to Lean, 610 s
  and 3.03 GB. `make proofs` in `tests/control`, `tests/straight`,
  `tests/hash` and six examples (`calldata`, `merkle`, `math`,
  `algebra`, `babyjubjub`, `poseidon2`) wrote every generated file as
  it was: what the reader reads of the functions already there is
  unchanged.
