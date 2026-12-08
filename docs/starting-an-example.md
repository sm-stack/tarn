# Starting an example

How to carry one function from a Lean source to a proved code, a
comparison in revm and the files a Solidity project takes. This is a
guide and no record: the reasons for what is here are in `docs/design/`.
Copy `examples/math` for the frame (one directory, several kernels, no
constants and no crate), and `examples/mimc` for `make pack`.

## The files

A directory under `examples/` (something deployed elsewhere, with its
baseline) or `tests/` (a kernel written to take a rule of the checker or
a path of the optimizer), both at the same depth: the Makefile and the
Lake package read the root as `../..` and `../../../formal`.

| File | What it is for |
|---|---|
| `formal/lakefile.toml`, `lean-toolchain` | a Lake package that requires `../../../formal` |
| `formal/<Name>/<Function>.lean` | the source: an ordinary Lean function with `plain_kernel f` after it (README, "A kernel as an ordinary function"), or a kernel written with `Build` |
| `formal/Export.lean` | `lake env lean --run Export.lean <kernel>` prints the kernel's graph, the text `adder` reads |
| `formal/Gen.lean` | names each kernel for `Adder.Gen.main`: it runs both checks and writes the proof file and the tamper files |
| `formal/<Name>/<Function>Artifact.lean` | written by `Gen`, never by hand: the code, and one `decide +kernel` a segment |
| `formal/<Name>/Statements.lean` | the final theorem, what a reader has to read for it, and its axioms pinned |
| `artifacts/<kernel>.hex`, `.ir`, `.facts`, `.plan` or `.wit`, `.gas` | written by `adder lean`: the code, the kernel of words, the facts of the upper check, the plan (a kernel that branches, requires or loops) or the witness (straight code), and what the cost model says of the code |
| `baseline/` | a forge project with the Solidity the code is compared with: `foundry.toml` with solc 0.8.34, via-IR, 500 runs and `out = "out-r500"`; a library behind one external function, or the code as deployed |
| `pack/` | only where the code is packed: a forge project as a user's would be (`docs/design/packaging.md`) |
| `out/` | everything else derived; git ignores it |
| `Makefile` | the targets below |

## The Makefile's targets, in the order they are first run

1. `regen`: `lake build <Name>.<Function>`, then `Export` writes
   `out/<kernel>.graph`, then `adder lean out/<kernel>.graph artifacts
   <kernel>` writes the five files, then `proofs`.
2. `proofs`: `Gen <kernel> structured <Module> <hex> <ir> <facts> <plan>
   <out.lean>` (or `artifact ... <wit>` for straight code that has a
   `.wit`) writes the proof file. `Gen` fails here if either check does.
3. `lean`: `lake build`, the proof file and `Statements.lean` with it.
4. `tamper`: `Gen` writes corrupted copies and `lake env lean` checks
   that each is refused.
5. `diff`: `forge build` in `baseline/`, then `evmrun diff` on 5,000
   inputs, and on inputs of each kind random words do not reach.
6. `cost`: `evmrun cost`, the cost model beside the runs.
7. `pack`, where the code is packed.

`check` is `lean tamper diff cost` (and `pack`): what `make check` at the
root runs for every example. `regen` is run by hand after a change to
the source or to `src/`.

## The final theorem

State it in `Statements.lean` about the function as written, for every
call: `cd : Call` and no hypothesis. A function that requires nothing
returns a list of words and is stated with `Returns`; one that may
revert returns an `Outcome` and is stated with `Runs`. `plain_kernel f`
gives `f.kernel` and an equation, `f.denote` or `f.outcome`, that turns
what the artifact proves into the function:

    def powCode : List Nat := PowArtifact.code

    theorem pow_bytecode (cd : Call) :
        Runs cd powCode (pow (cd 4) (cd 36) (cd 68)) := by
      have h : Runs cd powCode (outcome pow.kernel cd) := PowArtifact.runs cd
      rwa [pow.outcome] at h

    /-- info: 'Exp.pow_bytecode' depends on axioms: [propext, Quot.sound] -/
    #guard_msgs in
    #print axioms pow_bytecode

With `Returns` the two lines are `Returns cd code (denote f.kernel cd)`
from `Artifact.returns cd` and `rwa [f.denote]`. A function of the call
itself (`def f (cd : Call) : Outcome`) is stated as `Runs cd code (f
cd)`. Say at the head of the file which three things a reader reads: for
an ordinary function they are the function, `Plain.lean` and `Evm.lean`,
and the `rfl` line that pins the modulus.

## What Solidity's decoder checks

A code compiled here is the function and nothing else: it does not look
at the selector, and it has no decoder. Where the baseline is an
external Solidity function, solc reverts with no data on a call that
sends a value, whose data is too short, or whose argument is no value of
its type. To agree with it on every call, write those as requirements,
before anything else (all revert with no data, so their order changes
only what a call that fails costs):

    def powChecked (cd : Call) : Outcome :=
      .require (wiszero (callValue cd)) [] <|          -- not payable
      .require (wiszero (wlt (dataSize cd) 100)) [] <|   -- 4 + 3 words
      .require (wlt (cd 4) (2 ^ 128)) [] <|              -- a uint128
      .require (wlt (cd 36) (2 ^ 128)) [] <|
      .require (wlt (cd 68) (2 ^ 128)) [] <|
      pow (cd 4) (cd 36) (cd 68)

`examples/calldata`'s `sumChecked` has those of a dynamic array: the
offset and the length below 2^64, and the data holding every element.
Without them the code is the function of the words as they are, which is
what the interface `adder pack` writes says of each parameter. They are
part of the source, so the theorem states them.

## A branch on a word of the call as it is

`if x = 0 then ... else ...` with `x` a word of the call's data, read by
nothing before the branch, is not laid out today: `adder lean` answers
`no stack arrangement within reach: it reads a value that is not among
the ... on the stack`. A test that is computed is laid out: `if wiszero
x = 0 then (the side for x not zero) else (the side for zero)`. The
theorem then states the function so written (`docs/design/calls.md`).

## Tamper files

A tamper file states, for corrupted copies of the artifact, that the
checker refuses each (`docs/design/testing.md`). Three commands of `Gen`
write them, and a kernel has those its shape gives rise to:

- `tamper <namespace> <artifact module> <hex> <ir> <plan or wit>
  <out.lean>`: the lower check, the code against the kernel of words.
  From a witness, wrong instructions in straight code; from a plan, the
  cases of its first loop if it has one, else of its first requirement.
  `Gen` writes none for a kernel that branches or loops on an input
  before that requirement, or branches before that loop.
- `tamper-facts <namespace> <artifact module> <hex> <ir> <facts>
  [<plan>] <out.lean>`: the upper check, the kernel of words against the
  source. Wrong bounds of sums and products, a node said to be another,
  a branch with its sides exchanged, a calldata word at another offset,
  a requirement that reverts with other data. It applies to any kernel;
  give the plan too for one that loops. Have it where the kernel has
  arithmetic modulo the modulus, a loop or a requirement.
- `tamper-calls <namespace> <hex> <ir> <plan> <out.lean> [kinds]`: a
  kernel that calls functions, or has one branch for several choices of
  one test. Each kind named must be written, or `Gen` fails.

## Inputs for `evmrun diff` and `evmrun cost`

`evmrun diff <baseline> <code> <nwords> <count> [<selector>]` sends
random words. Most functions need more:

- `cap:<word>:<n>` keeps argument `<word>` below `<n>`, a word in
  decimal or `0x` and hex: `cap:0:0x100000000000000000000000000000000`
  for a `uint128`.
- `bits:<word>` shifts the argument right by 0 to 256 bits in turn:
  every size.
- `in:<file>` runs the file's inputs first, a line each as hex, with the
  answer expected after a space if there is one. The example's crate
  writes them where no random word reaches a path (a point on a curve).
- `value:<n>` sends that much with each call.
- `evmrun gas <code> <calldata>` and `evmrun prof <code> cd:<calldata>`
  are one call; a call that reverts is given with `err=`.

`evmrun cost <code> <gas file> <nwords> <count> ...` takes the same
arguments and asks more: some call that returns must take the model's
costlier path, and each loop a turn. Name inputs that do. Where no call
can take that path (the model adds up the dearer side of every branch,
and no one call takes them all), say `path:any`: every call is still
held to the price of the way it took.
