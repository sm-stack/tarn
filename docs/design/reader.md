# A kernel read from an ordinary Lean function

`plain_kernel` and what it reads: the arithmetic of `Plain.lean`, loops
(`iterate`), a loop taken several turns at a time, functions
(`@[plain_fn]`), a choice between outcomes, and a function written
with `do`.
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
  `f.denote : f.kernel.denote cd = f (cd 4) (cd 36) …`, or `f.outcome`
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

## A count with a bound: a function by cases, 2026-12-09

Asked: whether a loop of a small count can be entered in the middle
of its copies without a rule of a checker. It can, where the loop is
a function's and the bound is plain at each call.

- **What is declared.** For a function `g` marked `plain_fn` whose
  body loops a parameter's count of times and returns a number, where
  every place it is called under `f` gives a count the reader bounds
  (`bound`: a number written, a mask `wand x m`, a remainder
  `wmod x m`, a number written less such a one, what a `let` names;
  the greatest over the calls, from 1 to `uptoMost`, 8):
  `g.upto<n>`, a `choose` on `weq count k` for `k` from 0 to `n - 1`
  and the case `n` with no test, each case the body with the count
  written, so that its loop is read written out as any loop of a
  written count is; and `g.upto<n>.same`, that while the count is at
  most `n` it is `g`, a term over `upto_eq` (`PlainProps.lean`, by
  induction on the tests). Then each definition from `f` down that
  reaches it once more with it in `g`'s place (`c.upto`,
  `c.upto.same : @c.upto = @c` by `simp`, the condition discharged at
  each call by the tactic `plain_bound`, which builds the proof from
  `wand_le_right`, `wmod_le` and `wsub_le`). `plain_kernel f placing`
  declares the kernel read from `f.upto` under that name, stating
  `f`: the mechanism of `unrolled` and `counted`. No keyword is new.
- **Nothing below the reader changed.** The kernel is one with no
  loop in `g`: a chain of tests of one node, which the optimizer
  already lays out as a jump by a table, and both checkers already
  follow (`ways_to`). `Lang.lean`, `Plain.lean`, `Evm.lean` and
  `Check.lean` are untouched; `PlainProps.lean` and `Read.lean` are
  not read to trust a theorem.
- **A bound too small is refused by the proof.** `uptoForm f (less :=
  1)` takes each bound one smaller: `plain_bound` cannot show the
  count within it, the rewriting makes no progress, `c.upto.same` has
  no proof, and nothing is declared (`tests/hash`, `Pieces.lean`,
  under `#guard_msgs`). The theorem of a function by cases is checked
  by Lean's kernel as it is declared, not put off.
- **Estimated and written.** 380 lines of `Read.lean` and 60 of
  `PlainProps.lean` estimated; 220 and 43 written (`git diff --stat`).
- **Measured.** Held-out plain `sphincs`, `chain` at most three steps
  at its 64 calls: 100,428 to **88,565**, the code byte for byte the
  one rewritten by hand (`layout.md`). `tests/hash`'s `hops`, two
  walks of at most five steps, one bound a remainder's and one a
  mask's under a `wsub`: 263 B, no loop, 594 gas a call in the mean
  for the Solidity's 1,886 on 5,000 inputs (`evmrun diff`), each call
  at the model's price (`evmrun cost`).
- **The cases without the bound.** Cases 0 to 3 and past them the
  loop itself holds with no condition; measured on the same source it
  is 89,525, 960 over: one test more a chain and the loop kept. Not
  declared.
- **Which form is laid out is not the cost model's yet.** The model
  prices a function by cases at its dearest case and a loop at one
  turn, a loop in a function once however often it is called, and
  `--turns` moves neither: 111,416 for `upto` and 100,437 for `chain`
  written out, where the runs have 88,565 and 100,428. The held-out
  Makefile names the form (`testing.md`, defects).
- **Not done.** A loop in a function's own body, not a `plain_fn`'s
  parameter: the cases would be a choice for each word of the loop's
  state. A function that returns a tuple. A bound that is not plain
  from the term at the call: one that needs a fact about an argument.
  A `for` with a `break`, whose count is not known before it runs.
  `leaf4` of `tests/hash` has such a bound (3) and gets `leaf4.upto`
  declared; its artifacts are not built from it and are the bytes
  they were.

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
- Between every function called and every function written out,
  since 2026-12-09: `plain_kernel f placing`, after `plain_kernel f
  called`, declares for each function `g` marked `plain_fn` that `f`
  reaches (through the definitions it names that are no part of Lean or
  of this library) a kernel `f.placing.g`, read from `f` with `g` alone
  written out where it is called; with functions named, for those
  alone. Each theorem states `f`. One that cannot be read so, a loop
  then lying inside a loop, is left out and said. Each is a form the
  optimizer may be given (`--form g=<graph>`), and it keeps the
  cheapest; one whose code is past what a contract may hold is no
  candidate. No rule of a checker and no certificate: the reader proves
  each reading against the function as it does `f.placed` and `f.by4`.
  The first users and what they gave: `layout.md`, rows 0 and 2 built.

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

## A choice joined before what follows it

Evaluated on 2026-12-07 and not built. The reason is a library read as
it is written (`testing.md`, `computeSwapStep`: 30,600 ends, 215,481
bindings), and what the reader does today with it was measured on a
chain written for the purpose, in a copy of the library: `step t x k :=
if wlt t x ≠ 0 then .require (wlt x 1000) [1] (k (wadd x t)) else k
(wmul x 3)`, called n times in a row, each on what the one before gave.
`plain_kernel` of it took 2.9 s at n = 4, 5.1 s at 6, 13.4 s at 8 and
56.3 s at 10 (the whole file, 1.5 s of it Lean starting): twice for each
choice more, 1,024 ends at 10.

- The shape. `Prog` gets one constructor, `join ne t a b m rest`: `a`
  where `t` is not zero and `b` where it is, each a side as today
  (requirements, choices, and a `.ret` of `m` numbers), and `rest`, read
  once, with those `m` numbers bound as its next variables. A choice at
  the end of a body stays `choice`.
- Its meaning is the function's own `if`, as for `choice`, so that the
  body is tied to the function by unfolding. A side is given what
  follows it: `Prog.outThen K` is `K` of the numbers at a `.ret`,
  `.require c data` around the rest at a `.req`, and the `if` again at a
  choice. `Prog.out` of a join is `if t ≠ 0 then a.outThen K else
  b.outThen K` (or the other form, by `ne`) with `K vs := rest.out` on
  the variables with `vs` bound; `Prog.den` likewise.
- Its nodes are what a choice's are, and the kernel language does not
  change: each requirement of a side as `ite t c 1` or `ite t 1 c`
  (`sideAsks`), the `m` numbers as `ite t x y` pair by pair
  (`sideOuts`), both by `compAsked` as it is; then `rest` with the `m`
  nodes bound, its requirements after the sides'. The requirements and
  the values are then several choices on one test in one region, which
  is what `layout.md` lays out as one branch.
- What of `Expr.lean` is used as it is: `guard`, `zipIte`, `sideAsks`,
  `sideOuts`, `side`, `asks`, `Outcome.next`, `compAsked`, and the
  proofs `compAsked_ok`, `asks_append`, `asks_side`, `zipIte_den`,
  `sideOuts_den` (109 lines of proof with `side_next` and the case of
  `Prog.comp_ok`). `asks_side` is already stated for any outcome that
  follows the side (`X`), which is the rest here.
- What is written: the constructor and `outThen` (14 lines); a case in
  `Prog.den`, `Prog.out`, `Prog.comp` and `Prog.ok` (25); a line in
  each of the five functions and proofs that list the constructors (5);
  `outThen_next`, that a side given `K` is the side's outcome followed
  by `K` of what it returns, after `side_next` (17 there); that the
  outcome of two lists of requirements one after the other is the
  first's asked around the second's (10); and the case of
  `Prog.comp_ok`, which is the case of a choice (11 lines) before the
  case of a call's, which binds `m` results and goes on (36 lines), and
  some 15 to join the two. In all about 130 lines of `Expr.lean`,
  counted from those cases and lemmas as they stand. The choice at the
  end was 201 lines there, 87 in `Read.lean` and 86 in `ReadTest.lean`
  (`09da6c3`), and the estimate before it was half of that: so 130 to
  260.
- The reader. A side is read up to where it gives numbers to what was
  kept for later (`later`: the rest of a body that may revert, a
  metavariable), and stops there with those numbers as its `.ret`. If
  every way through both sides stops at the same one with as many
  numbers, the choice is a join: an item of the body, the `m` numbers
  bound, and what was kept is entered once. If not (a side ends, or
  the sides go on differently) the reading is undone and the choice is
  read as today. About 65 lines in `Read.lean`, counted from the 87 of
  the choice at the end (`side`, `choice`, `returned`, the two places
  `head` meets what was kept), and 60 of cases in `ReadTest.lean`.
- What it does not make linear: `f.link`. It is one equation, and
  Lean's kernel, comparing `K [x]` with the function's `k x` on one
  side and `K [y]` with `k y` on the other, unfolds the rest once for
  each: n joins in a row are 2^n comparisons of the last rest, though
  the body, the nodes and the code are of the size of the function.
  Reasoned from how the kernel compares, not measured apart; the 56 s
  above are reading, link and check together.
- Cutting the link, a second stage. For each join the reader writes the
  function's own rest as a definition, closed over the numbers bound
  around it (each is a metavariable the reader made and can name), and
  one equation by `kernel_rfl` that `rest.out` on any such numbers is
  that definition; a lemma of `Expr.lean` (a side given two things that
  agree on every list of numbers gives the same, by induction on a
  side, about 30 lines) carries it through the sides, and the equation
  for what stands before the join is stated with the definition's name
  where the rest was. Each rest is then compared once, with its numbers
  not known. About 120 lines in `Read.lean`, counted from `unroll` and
  `declare` (45 and 55 lines), which write definitions and theorems the
  same way; less sure than the counts above.
- The order: the join with one equation first, and `f.link` timed on
  `computeSwapStep` as its library writes it before the second stage is
  begun. Nothing trusted changes in either: `Prog` is the reader's, and
  the theorem states the function.
- Decided on 2026-12-07: put off. It is for `computeSwapStep`, and a
  function of that size has nothing to gain as a contract of its own.

### Where a choice Lean takes stands around a `wsub`

The defect found with the choice between outcomes (above), looked at
again in a copy of the library on 2026-12-07, and fixed the same day by
the one line of `Plain.lean` below (`language.md`, "`wsub` with its
constant first", has what was changed and checked).

- It needs neither the reader nor a requirement. `∀ a b, (if a + 2^256
  - b = 0 then 0 else 1) = if true = true then (if a + 2^256 - b = 0
  then 0 else 1) else 2`, by `rfl`, does not end in Lean's kernel (6 s
  allowed), nor with `% 2^256` on the number, which is `wsub`. With the
  constant first, `(2^256 + a - b) % 2^256`, it ends at once, as it
  does with `match true with` for the known `if`, and with `(a + b) %
  2^256`, `(a - b) % 2^256` or `(a + 5 - b) % 7` for the number.
- The cause, in two parts; the first measured with `Lean.Kernel.whnf`
  called on the terms, the second reasoned from the cases above that
  end and those that do not. First: the kernel's
  reduction of `a + c`, `a` not known and `c` a literal, takes time by
  the size of `c`: none at 12, 7.1 s for `a + 300000 - b`, no end at
  2^256, and `a + 2^256` alone does not end; `c + a` stops at once,
  since `Nat.add` recurses on its second operand and finds nothing to
  take apart. (Why one step of the sum is not enough for it was not
  read: the kernel's source is not in the toolchain.) Second: what
  makes the kernel reduce the number at all. Both sides are `ite`, the
  body's on a number not known and the function's on what is known;
  with the same head it compares their arguments, which differ, and
  then unfolds both at once. The body's `ite` unfolded is a recursor on
  `Nat.decEq v 0`, which needs `v` taken apart, and `v` is the `wsub`.
  Where the function's choice is a `match`, the heads differ, the
  kernel unfolds one side at a time, the known choice goes away first,
  and the two `ite`s that are left agree argument by argument with
  nothing reduced.
- So it is the first of these that any fix has to remove, and it is the
  same thing `denTup` was written around and `kernel_rfl` warns of: a
  sum with a large literal second.
- The fix that was tried: `wsub a b := (2 ^ 256 + a - b) % 2 ^ 256`,
  the constant first, in a second copy of the library. One line of
  `Plain.lean`, which is trusted: the number is the same, by
  `Nat.add_comm`. One proof stops being `rfl`, `bin_eval` in
  `Expr.lean`, whose case for `sub` is then that commutation (two
  lines); the library and `ReadTest.lean` build with nothing else
  changed, and the function that did not end (`if up then .require
  (wsub a b) [] ...`, the flag `true`) is tied in 1.5 s, its theorem on
  `propext` and `Quot.sound`. Not run: `make check`, so whether a proof
  under `examples/` or `tests/` unfolds `wsub` is not known.
  `Lang.lean` and `Evm.lean` keep `(a + W - b) % W` and nothing there
  is compared by unfolding against a function's text.
- The way that touches nothing trusted: the reader gives the kernel
  the function with its known choices already taken, a definition it
  writes, and proves that definition the function by `if_pos` and
  `if_neg` at each. It has to follow every definition the reader
  entered to reach the choice; not counted, and more than the line
  above by two orders.
- `wnot`, `2 ^ 256 - 1 - a`, has its constant first already. A user's
  own `wadd x c` with a large `c` second is the same defect in the
  user's text; `kernel_rfl` says so when it gives up.

## A function written with `do`

Built on 2026-12-09 (`Do.lean`, `Read.lean`; no trusted file changes:
`May` and `Outcome.of` were added to `Plain.lean` before it). The reason
is a verifier moved whole (`../archive/stark-verifier.md`, stage 1c-1): its source
raises with `throw`, assigns under `if`, and counts with Nat's `+`.

- What is read: a function that returns `May (List Nat)`. `if c then
  throw data` and `unless c do throw data` are requirements; an `if`
  whose sides assign, raise after a binding, or both return is a join;
  a test is `<`, `≤`, `>`, `≥`, `=`, `≠` of two numbers and `¬`, `∨`,
  `∧` of tests; Nat's `+`, `*`, `-` on numbers not known are bindings.
  Everything the reader read before is read as before, a loop
  (`iterate`) and a function kept as one among them.
- Its theorem: `f.outcome : f.kernel.outcome cd = Outcome.of (f cd (cd
  4) …)`, and of the bytes `Runs cd code (.of (f cd …))`. What is read
  of it is the function, `May` and `Outcome.of` in `Plain.lean`, Lean's
  `do`, `if`, `throw` and Nat's operations: nothing of `Do.lean`.
- A layer above `Prog`, which is untouched with `comp_ok`: `Dp`
  (`ret`, `let_`, `nat`, `req`, `need`, `join`, `loop`, `call`) with
  `Dp.run`, its meaning, and `Dp.prog`, the `Prog` it is read as.
  `run_prog` (and `run_whole`, with the functions it calls) says
  `Outcome.of` of the first is `Prog.out` of the second where `Dp.fits`
  passes; `outcome_plain` does the rest as for any body.
- The link is still by unfolding (`f.link`, `kernel_rfl`): `Dp.run` is
  written with what follows a body as a function of the numbers it
  gives, so a requirement is `ite c (.error data) rest` and a join `ite
  c (a … K) (b … K)`, which is what Lean's `do` makes once its join
  points (`__do_jp`, each a `have` of a function) are unfolded. A test
  is decided by the instance Lean elaborates (`Cnd.dec`). `unless` is a
  constructor of its own (`need`): `ite c rest (.error data)` is not
  `ite (¬c) (.error data) rest` for Lean's kernel.
- A join as a `Prog`: the test's word bound to a variable; each side's
  bindings, the first side's first, a requirement of a side asked under
  the tests around it (`guard`, as a choice's are); what the two sides
  give, which are atoms, chosen pair by pair (`zipIte`); then the rest,
  once. So `n` joins in a row are a body of the size of the function,
  not 2^n ends. The variables of a `Dp` are numbered as these bindings
  stand, which is how the reader numbers them as it goes: `Dp.prog`
  renames nothing.
- Nat's arithmetic: `Dp.fits` keeps a bound for each variable (`E.hi`:
  a calldata word and the call's numbers below 2^256, a comparison
  below 2, an AND below the smaller, a sum or a product by its
  operands') and lowers a variable's where a requirement outside every
  `if` passed (`learnB`). `a + b` is ADD and `a * b` MUL where the
  bounds put the result below 2^256; `a - b` is SUB where a requirement
  said `b ≤ a` of the two as atoms, and else `ite (lt a b) 0 (sub a
  b)`, which is Nat's subtraction for words. An argument is bound to a
  variable first, since a bound is of a variable.
- Refused, each with a case in `ReadTest.lean`: a `+` or `*` no bound
  holds to a word, with the operation as the function wrote it (`size *
  x`) and what to do; the compiled term has no line of the source, so
  the expression is what is named. Nat's arithmetic in a function that
  does not return `May`, or in a loop's body. In `x % 2 == 0` the
  remainder still fails after e-1. Sides that return lists of different
  lengths are also refused.
- What it does not do. A bound learned on a side of an `if`, from a
  requirement there or from the test, is not used on that side: `if x
  < 100 then r := x * 3` is refused unless `x` is bounded before the
  `if`. At this stage a helper ending in `if … then pure a else throw e`
  was refused when its caller bound the result. See e-1 below for helper
  results. A side that returns while the other goes on is refused.
  `f.link` is one equation still: where the
  kernel compares a join's two sides it unfolds the rest once for each,
  as recorded above for `Prog.join`; no function here is long enough
  for it to show.
- The test (`tests/do`): two of the examples' functions rewritten.
  `calldata`'s `sumChecked` with `throw` and its offsets as `off + 4`,
  `start + 31`, `first + n * 32`: the code and what the cost model says
  of it are the example's byte for byte (246 B). `exp64`'s `powChecked`
  with `pow`'s `if x = 0` as an `if` with `return` on each side: 6,493 B
  for 6,505 B, 6,184 gas for 6,217 on the costlier path by the model,
  the same on 5,512 edges and three sets of 5,000 inputs and 1,000 with
  a value sent (mean gas 0.993 to 0.996 of the example's). Why not the
  same bytes: a join tests the word of its test, ISZERO of `x` here
  with the sides the other way round, where the example's choice tests
  `x`; and the side's requirement stands at the join, before the other
  side's bindings (node 20 of the graph for node 1,178).
- The `if`s of a verifier's body (`tests/do/formal/Do/Layer.lean`, the
  turn of `commitAndOpenTrees`' loop over inner layers with its arrays
  left out: 4 `if`s, 3 join points in the `do` term, 10 ways through
  with the rest read once a side): one join, the three requirements,
  one end.
- Measured: `Do.lean` checks in 4 s and 630 MB; `tests/do`'s whole
  check 40 s, 2,383 MB in one process and 3,018 MB together.
- Lines: `Do.lean` 1,328, `Read.lean` 380 more, `ReadTest.lean` 130.
  `make rules` 164 s (2,446 MB, 4,674 MB together) and `make check` 774
  s (3,044 MB, 5,097 MB together), each with three threads to a Lean
  process and every Lean file built again.

## A `for` over a range

Built on 2026-12-09 (`Do.lean`, `For.lean`, `Read.lean`; no trusted
file and no rule of the checker changes). Stage 1c-2 of
`../archive/stark-verifier.md`: a loop of a set number of turns, no `break`, an
`if` in its body.

- What is read: in a function that returns `May`, `for i in [0:n] do`
  whose body assigns to the function's `let mut` variables, under an
  `if` or not. `n` is any number the function has, one a requirement
  bounds included (`if n ≥ 17 then throw []` before the loop). In the
  body `i` and `n - i` are read, and nothing else of Nat's arithmetic.
- The two probes asked before building. `forIn` over `[0:n]` in
  `Except ε` is the kernel's count of turns left by one lemma proved
  once, `forIn_turns` in `For.lean`: `forIn [0:n] s f = loopExc (fun r
  s => f (n - min r n) s) n s`, with `loopExc` in `Do.lean` counting
  down as `iterate` does. No loop needs a proof of its own. The lemma
  is about core's private `Std.Legacy.Range.forIn'.loop`, named through
  `mkPrivateNameCore`: a Lean that renames it fails at that line, in the
  library and not in a kernel's file. A bound of a sum that grows by a
  constant each turn is not got without a lemma of the loop: `Dp.fits`
  bounds a variable of a body by the count's bound alone (`forB`), so
  the `i` of a turn and `n - i` are words where `n` is, and a `+` on
  the state in a body is refused. The source bounds the count; a sum
  kept in the state is modular (`wadd`) or waits for stage 3's arrays,
  whose lengths are what such sums are held to.
- How the function is restated: `plain_kernel f` writes `f.counted`,
  the function with each `forIn` as a `loopExc` whose step takes the
  turns left (`n - i` as `min r n`, `i` as `n - min r n`), and proves
  `f.counted.same : @f.counted = @f` by `forIn_turns` and `sub_turn`.
  Everything after is read of `f.counted` and stated of `f`: the
  theorem names the function as written.
- The layer: `Dp.forl count init ws cw cr body rest`, whose state is a
  number or a `Prod` of numbers as Lean 4.33's `do` keeps it (`Tup`,
  `denTup` of `Expr.lean`, as `iterate`'s). Its `Prog` is the loop
  `iterate` reads as: the same node of the kernel. An `if` in the body
  that assigns is a join, so a choice of values pair by pair (`ite`),
  with no jump. `for_turns` holds `loopExc` to `iterate` where the body
  is plain (no requirement, no loop).
- The index costs a binding each time it is used: `n - min r n` is a
  SUB of the count carried into the body. Where a body reads only `n -
  i`, the turns left, the count is not carried and the code is that of
  the loop written with `iterate`.
- Refused, each with a case in `ReadTest.lean`: a count that is not a
  number of the function bounded to a word; `break` (`ForInStep.done`);
  `throw` in a body; a `for` in a `for`'s body. The last was to be made
  a function by the reader and is not: a kernel's loop in a loop is a
  loop in a function the outer body calls, and writing that function
  from a `Dp` (its arguments, its results, `run_whole` over it) is not
  built. A `for` is not unrolled either: `unrolled` is of `iterate`.
- The test (`tests/do/formal/Do/For.lean`), by `make -C tests/do same`,
  which is `cmp` of the code and of what the cost model says of it.
  `Do.rounds`, `tests/control`'s `roundsPlain` with `for` and its table
  read at `n - i`: `tests/control/artifacts/rounds-plain.hex` and
  `.gas` byte for byte (688 B). `Do.verify` and `Do.verifyAt`,
  `examples/merkle`'s two with `for` (the second with `if` assigning
  the pair to hash): the code `adder` gives the example's kernel as
  written with `iterate`, byte for byte (96 B and 103 B). The example's
  artifacts are not those: they are the forms that take four turns at a
  time (247 B, 274 B), which a `for` is not read as, and on the 5,000
  paths of `merkle-rs paths` the `for` costs more, 2,496 gas for 2,194
  and 2,669 for 2,348 in the mean (1.138 and 1.137). The graphs differ
  from the examples' in the order of nodes alone.
- `Gen` states a function that returns `May` with `Runs` though its
  kernel requires nothing (`Do.verify`): its reader's theorem is of an
  outcome. No generated file of an example or another test changes.
- Measured: `tests/do`'s whole check 25 s with the Lean files built,
  1,345 MB in one process and 1,403 MB together; regenerating its six
  artifacts 59 s (1,296 MB, 1,356 MB). `make rules` 119 s (1,626 MB,
  4,772 MB together) and `make check` 796 s (3,030 MB, 5,026 MB
  together), three threads to a Lean process.
- Lines: `Do.lean` 407 more (1,735), `For.lean` 82, `Read.lean` 180
  more, `ReadTest.lean` 85, the test 75 and its statements 60.

## A `for` a turn may leave: `break` and `throw`

Built on 2026-12-09 (`Do.lean`, `Read.lean`; no trusted file changes).
Stage 1c-3 of `../archive/stark-verifier.md`. What the checker and the optimizer
do with it is in `control-flow.md` (a loop the code leaves).

- What is read: in a `for i in [0:n] do` of a function that returns
  `May`, `break` and `throw data` under the body's `if`s, before, after
  or between its assignments. Each ends the turn. Where one side of an
  `if` ends the turn and the other goes on, what follows the `if` in
  the body is read as the side's that goes on (`mayIf` reads both sides
  `through`).
- The layer: `Dp.fore count init ws cw cr codes body rest`. Its loop in
  the kernel keeps one word more, first in the state: 0 while the loop
  goes on, 1 after a `break`, the place of the error in `codes` plus 2
  after a `throw`. A turn leaves `ite (var 0) (var 0) (evt ...)` for
  that word and, for each component, `ite (var 0) (what it had) (what
  the body gives)`. After the loop a requirement asks the word for each
  error of `codes`, in their order, with its bytes. `fore_turns` holds
  `loopExc` of the body to that loop, and `run_prog` goes through it.
  The kernel's loop takes every turn of the count; nothing of the
  kernel language, `Lang.lean` or `Plain.lean` was added for it.
- An `if` is `E.ite` everywhere in `Do.lean`: that a choice in a turn
  is computed with no branch is the optimizer's (a mask), and that the
  code leaves the loop at the first turn the word is set is the
  optimizer's and the checker's.
- An `if` whose two sides call a function is two calls and a choice of
  what they give. A turn then runs both: `_verify` below.
- Refused, each with its reason in the message: a `for` in a `for`'s
  body (as before); a `for` that may leave and assigns nothing in the
  word-only reader (`Dp`). `ReadTest.lean` reads `breaks`,
  `raisesIn` and `exitsBoth`.
- The tests (`tests/do/formal/Do/Stop.lean`, each against Solidity
  written here, `baseline/src/Stop.sol`, on 5,000 calls of `do-rs
  stop`): `sumUntil` (a `break` and a `throw` before the assignments),
  `firstOver` (a `break` on one side of an `if`, an assignment on the
  other), `mixUntil` (a call and a hash in the turn).
- Lines: `Do.lean` 1,010 more (2,745), `Read.lean` 123, `ReadTest.lean`
  54; the test 76, its Solidity 43, its inputs 70, its statements 54.

## A function that keeps arrays, 2026-12-10

`plain_kernel f` reads a function of `May (List Nat)` that keeps an
`Array Nat` as an `Ap` (`DoArr.lean`) and proves `f.outcome` by
`arr_plain` (`ArrPlain.lean`). What is read, what is not, the figures
and the gaps: `control-flow.md`, step c-3a, and "c-3a, completed" for
what `f.link` must not make the kernel unfold. `Read.lean`'s header has
the forms. A `throw` on a side of an `if` and in a turn of a `for`
of such a function (d-4, 2026-12-11): `../archive/stark-verifier.md`, "The layer
as written, built".

## Helper results and check-only array loops (e-1, 2026-12-12)

A helper that builds an array in a loop and returns it leaves two
binds in the caller. With a dynamic count, the kernel cannot unfold
the loop to an `Except.ok` or `Except.error`. Thus a bind of the loop
followed by `pure`, bound again to the caller's continuation, need
not reduce to the single bind in `Ap.run`. This was the type mismatch
at `dyn.link` in the nine-line reproducer.

The reader still tries reflexivity first. If the kernel rejects a
source link, `inlineLink` unfolds source helpers and simplifies that
side of the equation with associativity of bind, left identity, the
distribution of bind over a choice and the equations for equality
tests. The kernel checks the resulting proof against the original
statement. A timeout ends the check. No extra premise on the call
is needed.

`sideOf` inspects the payload type of `Except.ok`. Only a list goes
through the list constructor check. A word or tuple is taken apart
and rebuilt at the join, so the caller receives the helper's own result
type. Array functions can also call a pure `plain_fn` returning a tuple.
The reader recognizes equality of naturals, including `Nat.beq` and
`==` tested against true, before the decision procedure unfolds. A
pure choice between words by equality uses `choose` and `weq`.

An array loop whose only effects are checks has zero mutable words and
zero mutable arrays. Its `PUnit` can be polymorphic, so the range proof
and `loopExc` keep the state universe of the original `ForIn`. The turn
still returns a break flag. A failing turn must still be observable
even when the caller ignores the result. For an empty state,
`loopWitness` emits a projection of the first carried word, keeping
the count if the turn uses no word. This gives `ran` an actual loop
node. The projection binds no source variable. In `ArrPlain.lean`,
`sound_tail` proves that the extra nodes preserve the earlier bindings.
Loops with state emit no extra nodes. The restriction to an unguarded
top-level loop for turn requirements remains.

### Checks

`cd formal && lake build Adder.ReadTest` checks the outcomes of
`squareCount`, `priceSpread`, `sample`, `validated` and `scanned` on
every call. Each guards `#print axioms` against `[propext, Quot.sound]`.
`validated` checks error order against a later throw in the caller.
`scanned` uses neither index nor word in its turn, can break, and pins
the only requirement to `.ran 5`.

The held-out comparison used byte-identical copies of the probes in
`.context/heldout/stwo/port/out` and its `b` subdirectory. With
`D=.context/heldout/track-a/e1`, `zsh "$D/batch.sh"` runs
`lean --run` under the memory watch for each copy. `node "$D/compare.cjs"`
compares the first errors to the two saved `diagnostics.tsv` files,
ignoring paths, whitespace and the removal of the state restriction
from the generic diagnostic. An export requires exit zero and a graph
output line. The separate `lean "$D/Mini.lean"` went from exit 1 to 0.

| Probe set | Total | Exported before and after | New exports | Reached another error | Same error |
|---|---:|---:|---:|---:|---:|
| First | 76 | 9 | 4 | 8 | 55 |
| Second | 54 | 2 | 6 | 21 | 25 |
| Both | 130 | 11 | 10 | 29 | 80 |

All 11 earlier graphs matched the saved logs by `cmp`. The new graphs
have these line counts by `wc -l` on each export log.

| Probe | Lines per graph |
|---|---:|
| `packedLeaves` | 77 |
| `fixedLeavesK` | 72 |
| `dynamicLoadK` | 27 |
| `validateK` (includes `Q ran:8`) | 42 |
| `domainArrayC`, `domainArrayM`, `domainArrayW` | 55 |
| `domainIdxC`, `domainIdxM`, `domainIdxW` | 32 |

Of the 29 changed errors in `results.tsv`, 17 now reach nested loops
(including `friTree` and the M variants of positions, single, fold,
both fold steps, foldFirstGeneral and evalLine), 11 reach Nat range
arithmetic under `Id.run` (including `checkOods` and `keptPoint`), and
`traceTree` reaches `bytesAt`. These are still refusals. Among the
unchanged cases, `arrayResult` returns a list made by `Array.toList`.
Its list constructors are unknown at read time. This case still
fails the list check.

On separate copies, `#print axioms` for the reproducer and all ten
new outcomes gave only `[propext, Quot.sound]`. These proofs relate
the kernel outcome to the Lean function. They do not establish agreement
with Solidity, correctness of a cryptographic primitive, or a bytecode
or gas result for the new probes. No whole verifier was built here.

### Verification and memory

Both stage commands passed once with `LEAN_NUM_THREADS=3`. The 18
directories in `make check` passed. Summing the first field of the
`inputs agree` lines in `stageHeldout.log` gives 60,826 comparisons,
including repeated inputs across comparisons. The held-out gas ratios
below are from those same `evmrun diff` lines on existing artifacts.
They compare mean execution gas per input set.

| Function or package | Gas relative to its baseline |
|---|---:|
| sort | 0.347 |
| M31 batch inversion | 0.438–0.750 |
| CM31 batch inversion | 0.609–0.812 on error and mixed sets, **1.022 on valid inputs** |
| queries | 0.338–0.374 |
| draw | 0.843 |
| imt-do | 0.477 |
| rpow | **1.086** |
| sphincs-plain-row1 | **1.193–1.744** |
| sphincs-plain | **1.180–1.726** |

The watch sampled RSS every 250 ms, including child processes.
No run was killed or stopped. The two concurrent directory checks
can run more than two Lean child processes as Lake builds independent
modules. The probe batch ran at most two Lean processes at once.
The group column gives the largest simultaneous sum for one invocation
of the watch. Combined also counts concurrent jobs. All peaks are in MiB,
from `$D/runs.txt`.

| Command | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|
| `lean "$D/Mini.lean"` after the fix | 1.1 | 1368 | 1368 | 2867 |
| `lake build Adder.ReadTest` in formal | 11.3 | 2154 | 2213 | 3574 |
| `zsh "$D/batch.sh"` (maxima across probes) | — | 2665 | 2665 | 4064 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 559.4 | 3046 | 8775 | 8775 |
| `make heldout LEAN_NUM_THREADS=3` | 162.6 | 3002 | 4967 | 4967 |

The optimizer, exporter, trusted files and checker were unchanged.
The hashes from `git hash-object --stdin-paths` matched the index for
all 449 files from `git ls-files '*/artifacts/*'`. No optimizer rerun
was performed.

## Pure ranges and nested turns (e-4a, 2026-12-12)

A range in `Id.run` computes a state directly. The reader used to
unfold the implementation of the range iterator and try to read Nat
arithmetic on its dependent pair. `forIn_id_turns` now replaces the
iterator with `loopId` before reading the helper. The index is the
count minus the remaining turns, just as for a range in `May`.
`loopId_link` lifts a proof for one pure turn to the entire loop,
including early exit. The encoding maps Boolean fields to words by
`Bool.toNat`. The generated proof splits on these fields in the
turn, never on the count. It checks both the initial state and how
the caller uses the result. This supports inlined pure ranges in a
`May` entry point. The proof search still needs the corresponding bind
visible in the interpreter. It need not find a match behind an earlier
exceptional bind or a kept function.

Nested ranges use the array reader even with only word state.
Each frame numbers its own variables. The parent renumbers the
arguments and continuation of an inner loop, leaving its turn alone.
Values captured across two boundaries go through the parent. In
particular an outer index must be bound before entering another
range, even when the two counts coincide. The bound on a range
index follows from the bound on its count, so it can itself count
an inner range. For other Nat operations the array reader uses the
existing word bounds and the saturating subtraction rule of `Do`.

`Ap.comp` emits the inner body first. Its caller can ask that the
inner loop ran, just as the main graph can ask that the outer loop
ran. `ransOk` checks each such reference against the nodes in its
own frame. On failure the proof uses the static word count of the
frame and the first failure in requirement order. Only success needs
the values of its outputs. A loop that can fail must be unconditional
in its frame. The reader still refuses a fresh mutable allocation
inside a turn.

`cd formal && lake build Adder.ReadTest Adder.FactsTest` covers
`nestedFor`, `firstResult` (Boolean state and break), `passesResult`
(a triangular pure loop followed by a second range) and `rows`
(equal counts, an array update, two breaks and an inner throw).
The four outcome guards require exactly `[propext, Quot.sound]`.
Two hand checks of `isUnder` exercise a leave with an unresolved
choice. `agrees_sound` allows a join when both children denote
the requested slot. The search divides its budget between children
to bound work even on a graph with shared subexpressions.

### The point lookup

The local working directory `H=.context/heldout/stwo/e4` imports
the port's modules read-only. In the commands below `ROOT` and
`H` are exported absolute paths and `P=$H/../port`. The watch used
`LEAN_NUM_THREADS=3`. From the root, the watched shell ran

```sh
. "$H/env.sh"
"$L" Double.lean
sh probe.sh pointMay
"$ROOT/target/release/adder" lean pointMay.graph . pointMay
for step in gen proof statement tamper; do sh prove.sh "$step" pointMay; done
sh prepare.sh
sh measure.sh pointMay
```

The two additional wrappers of `repeatedDoubleXQM31` and
`canonicCosetVanishing` both passed the outcome check with
`[propext, Quot.sound]`. The point graph has 93 lines.
`StatementpointMay.lean` checks
`Probe.pointMay_bytecode (cd : Call) : Runs cd ArtifactpointMay.code (.of (pointMay (cd 4)))`
with exactly the same axioms. The artifact has 58 kernel decisions
and all 45 tamper cases were rejected (`grep -c 'decide +kernel'`
on the two generated files and Lean on each). Both ROM reads use
the guarded rule. The last index-bound change left the exported
graph identical by `cmp`. The proof and measurements were repeated
against that graph.

| Runtime | Bytes | Mean gas | Adder / solc |
|---|---:|---:|---:|
| CircleDomain adapter, solc 0.8.36 via IR, 500 runs, Cancun | 1,360 | 2,333 | |
| Adder | 1,301 | 2,926 | **1.254** |

`measure.sh` ran `evmrun diff pointMay.base.hex pointMay.hex 0 0 00000000 in:point.txt`
and `evmrun cost pointMay.hex pointMay.gas 0 0 00000000 in:point.txt path:any`.
All 3,321 calls agreed, none reverted, and every call matched its
modelled price. The sample covered all six ways through the loop
in 25,459 turns. No call took exactly the model's 472 gas scenario
(one turn on the costlier path). The theorem covers every call in
the Lean model. Solidity equivalence and gas are measured only.
It makes no claim about protocol soundness or a whole verifier.

### Which diagnostics moved

The e-1 list of 17 nested and 11 range cases was the subset whose
diagnostic **changed in e-1**. The same two errors were already
present for another 32 probes. These are variant counts, not counts
of independent algorithms. The rerun used both groups, plus
`boundaries` separately. From the root with the variables above,
the two lists and watched commands were

```sh
for t in moved same; do
  case "$t" in moved) f=cohort;; same) f=other;; esac
  awk -F '\t' -v t="$t" '$1==t && ($5=="nested" || $5=="range"){print $2,$3,$5}' \
    .context/heldout/track-a/e1/results.tsv > "$H/$f.txt"
done
cd "$H"
sh batch.sh $(cut -d' ' -f1 cohort.txt) boundaries
sh batch.sh $(cut -d' ' -f1 other.txt)
```

The local script took copies of the existing `Test*.lean` files,
set `adder.kernelSeconds` to 7 per equation, printed outcome axioms,
and ran the export with `lean --run`. A successful log starts with
the axiom line. `tail -n+2 "$k.log" | wc -l` counts the graph lines.
Batch exit status alone does not imply that any individual probe passed.

| e-1 group | Probes | Export | Allocation in turn | `Ap.checked` | Other error | Timed out |
|---|---:|---:|---:|---:|---:|---:|
| Changed to nested | 17 | 4 | 5 | 5 | 1 | 2 |
| Changed to range | 11 | 0 | 1 | 3 | 4 | 3 |
| Already nested | 24 | 6 | 9 | 5 | 2 | 2 |
| Already range | 8 | 2 | 0 | 0 | 6 | 0 |

All twelve exports reported `[propext, Quot.sound]`.

| Probe variants | Graph lines each |
|---|---:|
| `foldStep2C`, `foldStep2M` | 1,145 |
| `foldStep3C`, `foldStep3M` | 2,269 |
| `lineStep2C`, `lineStep2M` | 1,125 |
| `lineStep3C`, `lineStep3M` | 2,282 |
| `externalLinearK` | 886 |
| `externalLinearInvK` | 1,349 |
| `pointMay`, `pointW` | 93 |

`friTree`, `subsets` and `evalLineM` reached `Ap.checked` and
failed. `inplace` reached a kernel type mismatch in its link.
`keptPoint` needs the pure loop behind a kept call. The timed-out
equations were positions C/M/W, foldStep2W, foldStep3W, evaluator,
keptLinear and, outside the table, boundaries. They are inconclusive.
In an earlier 25-second diagnostic before fixing outer indices,
both external linear probes and boundaries also timed out.

Running `"$ROOT/target/release/adder" lean "$k.graph" . "$k"`
on each external linear graph failed at the explicit nested range
refusal in `src/codegen/structured.rs`. The final graphs matched
the inputs to those runs by `cmp`. An inner loop needs a layout
that carries its parent's stack and live regions through its own
head, exits and continuation. `GenArr` also requires `plainAsks`
inside a turn and would have to carry a failing inner loop's
`ran` evidence. These are separate work for e-4b. No nested
bytecode, tamper or gas result is claimed here. The optimizer,
`GenArr`, `Lang`, `Plain`, `Evm` and `Check` are unchanged.

### Verification and memory

No watch kill or memory-limit retry. The equation timeouts above
are internal to the reader. The first diagnostic batch used 25
seconds per equation and peaked at 7,668 MiB for one process and
7,669 MiB for its group (7,859 MiB including concurrent work).
The final batches used 7 seconds. RSS in MiB was sampled every
100 ms over the process tree by `/tmp/adder-dx/e4/watch.pl`.
The peaks below are from its `runs.txt`. The two diagnostic rows
include failures and timeouts. Other rows exited successfully.

| Watched command | Seconds | Process | Group | Combined |
|---|---:|---:|---:|---:|
| `cd formal && lake build Adder.ReadTest` | 23.3 | 2,171 | 2,244 | 2,244 |
| `sh batch.sh $(cut -d' ' -f1 cohort.txt) boundaries` | 101.9 | 3,600 | 3,603 | 7,262 |
| `sh batch.sh $(cut -d' ' -f1 other.txt)` | 92.2 | 4,109 | 4,112 | 7,262 |
| Point sequence above, including optimizer | 30.9 | 1,444 | 1,448 | 3,279 |
| Point sequence with graph comparison, reusing bytecode and baseline | 9.2 | 1,446 | 1,451 | 2,811 |
| `make test` | 4.1 | 105 | 191 | 191 |
| `make check CHECK_JOBS=2 LEAN_NUM_THREADS=3` | 574.9 | 3,011 | 8,868 | 8,868 |
| `make rerun RERUN_JOBS=4 LEAN_NUM_THREADS=3` after `4b986c9` | 487.8 | 2,206 | 3,929 | 3,929 |
| `make heldout LEAN_NUM_THREADS=3` | 181.6 | 3,048 | 4,908 | 4,908 |

The rerun reproduced every tracked artifact byte for byte. The
held-out target separately compared its own corpora. Its losing
rows remain `rpow` (1.086), `sphincs-plain-row1` (1.193–1.744)
and `sphincs-plain` (1.180–1.726), measured by that target's
`evmrun diff` calls.

## Early returns, intervals and array construction (e-5a, 2026-12-12)

Lean elaborates a return from a loop as an optional result carried
beside the mutable state. The reader now flattens both children of
each product in projection order. Unit takes no space. An option
takes one word for presence followed by the payload fields, zero
when absent. The reader rebuilds the original product at a loop,
join or call boundary. At a match on a symbolic option it reads the
two constructor cases and selects by the tag. This supports fixed
products of numbers, Booleans, unit and options. An array can still
be carried beside an optional result. An optional array would need
ownership rules for the absent case and is refused, as are
variable-length list payloads.

`loopExc_link` in `For.lean` proves by induction that encoding the
state commutes with a turn and the continuation after the loop.
It preserves both early exits and exceptions. The link proof splits
the source state on product, option and Boolean constructors. For
an inner `Id.run`, the continuation is checked at a fresh loop
result. Rebuilding the test's decision instance there keeps it in
sync with the abstracted expression. Using the equations of
`Ap.run` at joins avoids reducing a preceding pure loop just to
expose the next branch. A source comparison is still visible at
this point. The reader takes a numeric choice to `choose` with
`wlt` or `weq` before a decision can unfold to `Nat.succ` or
`Decidable.rec`. This adds no rule for unrestricted successor
arithmetic.

For a unit-step range `[a:n]`, the count is the truncated natural
difference `n - a`. The induction for both monads keeps `a ≤ i`
and `i + r = max a n`. Thus reversed intervals take no turns, and
the index on an actual turn is `n - min r (n - a)`. The reader
binds this index in its own frame before reading any nested turn.
In a subtraction, a captured entry argument can be read again as
a calldata word with its original bound. Kept functions start with
an empty map of such arguments. Computed expressions still have to
pass the existing natural arithmetic bounds checks.

A literal with runtime fields becomes an allocation followed by
one write per field. Closed expressions are unfolded up to array
operations before testing for a constant table, so that even a
closed call through a helper to `Array.replicate` allocates mutable
storage. Closed literal tables still use ROM. The allocation must
be legal at that point in the program. The reader can also lower
a word followed by a fixed low-byte slice to two existing hash
parts by `hashSuffix`. This does not include a calldata slice.

`cd formal && lake build Adder.ReadTest` checks the axiom lists
of `searchPair`, `unitResult`, `windowSum`, `boundedSum`,
`accepted`, `runtimeTable`, `updateZero`, `prefixed` and
`searchWord`. Each `outcome` uses only `propext` and `Quot.sound`.
These are equalities with the exported kernel. They do not depend
on a successful EVM layout.
