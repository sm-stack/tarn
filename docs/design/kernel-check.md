# Checking in the kernel: the rules and what was measured

The whole account behind the rules `CLAUDE.md` keeps under "Checking in
the Kernel": each rule with the case it came from and its figures.
Moved from `CLAUDE.md` as it was written there; the figures are of when
each was measured.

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
  new in `Check.lean`, and is not built (the user, 2026-12-06: no such
  rule). The verifier's `tamper-calls` file is no longer written
  (`testing.md`); the figures that follow are of when it was. The verifier's `tamper-calls`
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

## A generated file after the checker moved to `Kernel.lean`, 2026-12-09

- Its head is `open Adder hiding <the names both languages have>` and
  `open Adder.Kernel`: `Node`, `Body`, `den`, `loopsOf` and the rest are
  then the checker's without overloads to resolve over a literal of
  thousands of nodes. The final statement names `Lang.lean`'s with
  `Adder.` before them, and is the same term as before.
- The source's kernel enters as `(compile k).nodes.map upNode` (and
  `bodies.map upBody`, `upReqs`), written the same way in every
  statement so that they match syntactically; the last step is
  `rw [← den_src μ cd (compile k)]` or `outcome_src`.
- Since 2026-12-10 that is the file of a kernel written with `Build`
  alone. A kernel read from a function is a `Kernel.Compiled` already:
  its file names `K.nodes`, `K.bodies` and `(downReqs K.requires)`,
  states `Runs cd code (K.outcome cd)` (or `K.denote`), and its last
  step is `rw [show upReqs (downReqs K.requires) = K.requires from by
  decide +kernel]`. Nothing of `Bridge.lean` is named.
- Measured before the move, on two artifacts, `lean -Dprofiler=true`:
  the source's check with `map upNode` in it takes 6.30 s for 5.99 s
  (1,761 nodes, 2,367 MB for 2,293) and, for a body of 2,189 nodes,
  2.99 s for 2.75 s (2,033 MB for 1,953); the last step elaborates in
  7 ms. A proof file as a whole is within a few percent of what it was.
