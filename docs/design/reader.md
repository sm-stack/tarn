# Reading a Lean function

[Read.lean](../../formal/Tarn/Surface/Read.lean) translates a supported Lean
definition into a kernel and constructs an equation relating the two.
The reader runs during elaboration. The kernel checks its output.
A successful translation still needs a [bytecode proof](layers.md).

## Reader modules

Import `Tarn.Surface.Read` for the commands. The facade loads seven modules
under [Read](../../formal/Tarn/Surface/Read/). The passes live alongside
the reader in [ApPass](../../formal/Tarn/Surface/ApPass.lean).

| Module under `Tarn.Surface` | Lines | Responsibility |
| --- | ---: | --- |
| `Read` | 133 | Public reader API |
| `Do` | 638 | Conditions, word bounds and their proofs |
| `Read.Base` | 817 | Reader state, slot markers and diagnostics |
| `Read.Transform` | 760 | Source preparation, ABI adapters and frame discovery |
| `Read.Unroll` | 310 | Groups of turns for `tarn.unroll` and their equations |
| `Read.Reify` | 1,593 | Symbolic evaluation and binding assembly |
| `Read.Program` | 194 | Frame ordering, slot erasure and term reifiers |
| `Read.Link` | 1,084 | Equations for the source and retained helpers |
| `Read.Driver` | 618 | Literal checks, commands and outcome theorems |
| `ApPass` | 2,050 | Pure scheduling, capture thinning and proofs |

On the DX-9B base, `Do.lean` had 2,585 lines and the six `Read/`
modules had 5,236. DX-9C reduces them to 638 and 4,941 lines
respectively, a net reduction of 2,242 lines across those seven files.

`Program` builds the entry and frame table from one reading. It strips slot
markers before scheduling. The public `scheduled%` reifier applies the same
pure functions as the driver.

## Find the specification

Start with the entry configured in `Tarn.toml`.
Run `tarn audit --summary` in the project. It selects the specification export,
prints the entry type, definition and axioms, lists canonical signatures
and selectors, and prints definitions reached from the entry.

Review all of the following before comparing a generated graph.

1. Which user modules does the export import?
2. Which handlers do their annotations register?
3. Does the wrapper reject the intended short and payable calls?
4. Which conversions enforce narrow argument types?
5. What does each handler do on a failed precompile?
6. How does a successful result become return bytes?

[PreludeSpec](../../formal/Tarn/Surface/PreludeSpec.lean) defines runtime
operations. [Prelude](../../formal/Tarn/Prelude.lean) supplies syntax and
entry generation. Read the generated code against `Types`, `Pure`,
`Cursor`, `PreludeABI` and `DynamicReturn` where applicable.

The imported definitions give meaning to the elaborated terms.
An expansion can be well typed and still express a different contract
from the one the author intends. Inspection exposes that distinction.

## The ordinary function path

For a pure function `f` returning a number, a list of numbers or an
`Outcome`, `plain_kernel f` produces declarations that
separate reading from the proof about the resulting nodes.

| Declaration | Role |
| --- | --- |
| `f.read` | The chosen modulus and body |
| `f.expr` | First-order bindings, requirements and results |
| `f.link` | The body agrees with the definition |
| `f.kernel` | The compiled nodes |
| `f.checked` | The body passes `Prog.checked` |
| `f.denote` or `f.outcome` | The equation used by the final theorem |

The ordinary word parameters correspond to `cd 4`, `cd 36` and so on.
An optional leading `cd : Call` gives access to size, value, hashes
and computed offsets. It does not consume a parameter word.

The reader reduces terms whose structure is known. A pair can be
projected and a fold over a list of constants can be expanded.
An input word remains symbolic. The reader represents its consumers
as operations on earlier bindings.

A variable in [Expr](../../formal/Tarn/Surface/Expr.lean) names its binding
by number. A trie provides lookup without traversing the prefix of a
large program. `denote_plain` and `outcome_plain` connect this
representation to the corresponding kernel semantics.

## Unknown values

Recursion on a literal can disappear while reading.
A general recursion on an unknown input needs a supported loop form.
An unsupported match on unknown data can fail at the reader even
when ordinary Lean evaluates it successfully on every test input.

Use the appropriate arithmetic for the intended function.

- Word operations such as `wadd` implement wrapping explicitly.
- Natural arithmetic needs a bound where the reader represents it by
  a word operation. In particular, subtraction on naturals saturates.
- Residue operations name one kernel modulus. A congruent value cannot
  be used as an exact word without suitable evidence.
- A word literal must fit below `2^256`.

See [language](language.md) for the model and [checked bounds](ux-surface-dsl.md)
for facts inferred from guards.

## Iteration in pure functions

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
  A word needs no residue invariant. A residue is kept only where the component starts
  from a node of field arithmetic and each turn leaves one, which the
  reader decides and a check Lean's kernel computes confirms
  (`Prog.checked`: `residues`, and `readsB` for where a `loop` node starts
  from); a turn that leaves another component as it is leaves what that
  one is. What the step reads from outside the loop the kernel carries in
  its state: as a residue where the step gives it to `fadd`, `fmul`,
  `fneg` or `felt` alone (`cr`, `strict`), and as the word it is anywhere
  else (`cw`). The remaining count is an exact word.

For `entryAt table r` the in-range index is `r - 1`.
Use `entryAt_of_le` in [PlainProps](../../formal/Tarn/Surface/PlainProps.lean)
when deriving the indexed form. Preserve the distinction between
a countdown and an increasing source index.

## Unrolled and bounded forms

A `for` of a `Pure` function is grouped where `tarn.unroll` asks, in `lowerEntry`:
`Unroll.loops` writes each loop with a count of the call as a loop of groups and one of
the turns that remain. `grouped` proves the two equal to the source for every
count. A turn that reads its index is given it in word operations, which needs a
count of at most 2^256 (`groupedWord`). `tail_same` carries that bound from the decoding
of an array to the loops after it. With the default of 1 the pass does nothing.

`plain_kernel f unrolled 4 8` requests additional loop forms.
Where a step ignores the remaining count, `iterateBy` groups steps by
a power of two. For groups of four, a count of ten executes two groups
and two residual steps. `iterateBy_eq` proves equality for all counts.

A turn that observes the remaining count needs its original sequence
of counter values. Blindly repeating the same turn would read the
wrong table entry. Keep this dependency visible when reducing a case.

The `upto` transformation specializes small bounded helper counts.
Each case expands the literal count and the last case relies on the
upper bound. The equality needs that bound at each call. A convenient
maximum observed in a workload supplies no evidence for this step.

## Shared definitions

`@[internal]` requests a retained helper. The body can be read once
and each invocation can name its results. For pure `Prog` kernels,
`Prog.fn` and `Prog.call` represent this relationship.

For a pure function, an alternative `f.placed.kernel` can expand helpers at their uses.
Its equation still states the original function.
`plain_kernel f called` limits the reading to the
called form when expansion is impractical.
For a word-only `May` entry, use `plain_kernel f called` followed by
`plain_kernel f placing g` to request a variant that expands just `g`.

Project builds can set `[build].frames`. An explicit list marks named
definitions. An empty list keeps source annotations without discovery.
`frames = "auto"` requests discovery. An explicitly selected automatic
split also requests discovery when the list is omitted.

[plan.rs](../../src/project/plan.rs) keeps the three apart as `Source`,
`Discover` and `Explicit`. A plan of an export is one of them, whether a
function over an array is cut down to one of words, and what is inlined,
outlined or refined. All of it names the directory of a trial and the
trial in a kept search, so two sets of frames with the same calls to inline
share neither. The template reads `null` as `Discover` and `[]` as `Source`.

### A set that no one asked for

Discovery sees sizes and callers and no gas, so it also marks small helpers under
a loop. Where the manifest has no list (`frames` is absent or `"auto"`), a build
that proves tries one more set, after its own has a layout with a proof
([sets.rs](../../src/project/optimize/sets.rs)). `frame_plan::priced` keeps a
frame that discovery found where

    calls x overhead <= (sites - 1) x bytes x 200 / runs

The calls are those of the workload on one layout of the discovered set, or by a
fixed number of turns where it has none. A frame with a loop or an array stays:
it is there for the stack and not for its bytes. So may one with a single caller
be, which saves no bytes at all: where the set has no layout, those are put back
and it is searched once more.

A method that no case calls has no cost to compare, and a frame that no case runs
looks free. So where `costs.json` has a method under `uncalled` no other set is
tried. A way through a method that no case takes is not seen.

The set is taken only with a proof, where no case costs more (one that reverts
may cost 16 gas more) and gas and deployment together do not either. Up to four
layouts are asked for a proof, and none after two that fail at one rule and
node. A list is an answer, an empty one too: nothing runs beside it. The same
holds for `--fast`, `--no-verify`, `--allow-oversize` and a project with no case.

Whatever fails in the set loses that set alone: its export, its search or its
proof. `costs.json` has the reason under `discarded`, and the outcome is kept, so
the next build of the same source does not try again. An error that no limit and
no rule gave is no such answer: the next build tries again, and `--strict-trials`
ends with it, as with a proof that the generator should have. So does a set that
something outside stopped. A runtime with a wrong answer and a failed check of
the compiler's own end every build. One that ends here leaves no bytes.

One `lean` at a time reads such a set. It is ended at 3,500 MB, or at what
`--trial-memory` says, and so is each process that generates or checks its proof
([capacity.rs](../../src/project/capacity.rs)). That is no answer to keep, since
the memory is sampled and the limit is the user's: the build goes on, a strict one
too, and the next one tries again. An export with frames expanded or
shared is held to the same, in any set: past it that trial is lost and the build
goes on with the frames as they are. `-M` alone does not hold an export there:
the kernel looks at times and the elaborator never, and one was at 4,026 MB when
it stopped. The search reads the graph where the export left it, so the files of
the manifest's set stay as they are. Those of a set that is cheaper become
`Export` for its proof. Where that is refused, the first export and its proof are
made again. Equations of the library (`Refined`) are not tried in the other set.

A manifest whose own set has no layout or no proof fails as before, also where
another set would do.

`.tarn/out/<name>.export.json` records the plan of the bytes, the frames that
the reader gave, whose order is their ids, and the digest of the graph.
`--proof-only` and `tarn audit` export by this record and not by the manifest,
which may ask for other frames by then. If the source gives another graph than
the recorded one, they say so and go on to the proof, which decides.

The [export template](../../src/project/Export.lean) applies these
settings before reification. Distinguish the source declaration from
a particular placement selected by the optimizer.
See [calls](calls.md) for argument and result conventions.

## Statements in do notation

All imperative entries use [Ap](../../formal/Tarn/Surface/DoArr.lean),
including a `May` function with only word bindings. `Pure` and `Id`
frontends lower their actions to Core before the reader builds the same
program. The result type determines the path. No scan for array usage
is necessary.

The reader emits `f.rawFns` and `f.raw`. The source equation `f.link`
refers to this reading. The verified passes produce `f.fns` and `f.body`.
The kernel checks `Ap.checked` on these definitions, and `arr_plain`
connects them to the compiled outcome. [Do](../../formal/Tarn/Surface/Do.lean)
contains the shared conditions, arithmetic bounds and soundness lemmas.
`Core.lean` imports it directly.

The pure expression reader still produces `Prog` for low-level kernels.
`entryAt` in a turn needs the scalar field table operation in `Prog`.
The [rounds test](../../tests/do/formal/Do/For.lean) shows how to write
that kernel directly and prove its outcome agrees with the Lean loop.
`Build`, `Prog` and the scalar proof generator also support direct tests
of the checker. Run `make -C tests/do scalar` to generate the table,
branch and early-exit proofs and check the rejected mutations.

### Control flow in `Ap`

- A guard that throws becomes a requirement.
- Natural subtraction retains its saturating semantics. The range index
  has a dedicated exact subtraction because the loop bounds justify it.
- Two assignments can meet before a common continuation.
- A side that terminates has no later assignment to perform.
- A return or throw under a conditional must preserve the selected
  value or exact error data.

The reader can reduce helper binds using linking equations.
The resulting theorem still names the source through `Outcome.of`.
Follow the equation when a transformed body looks different from the
original sequence of statements.

## Range loops

[For](../../formal/Tarn/Surface/For.lean) relates Lean range iteration to
counted turns. Its proof depends on the implementation of the range
loop in the pinned Lean v4.36.0 toolchain.

`Surface.foldRange` uses Lean’s range iterator directly. The proof in
[Range](../../formal/Tarn/Proof/Range.lean) relates that iterator to a
list fold without `Classical.choice`. The reader uses `foldRange_core`
to rewrite the fold as a countdown. This keeps the public definition
compatible with the SPHINCS-160 Mathlib bridge.

A unit-step interval `[a:n]` takes `n - a` turns using truncated
subtraction. An empty or reversed interval executes no body.
Check a nonzero start and a single-element interval when testing an
index calculation.

Mutable bindings become loop state. A turn can update one component
and leave another untouched. A break carries the values at the point
of the break. A throw supplies its payload to the failing path.
See [control flow](control-flow.md) for the corresponding continuations.

## Arrays

[DoArr](../../formal/Tarn/Surface/DoArr.lean) gives an array program `Ap` its
meaning. [ArrPlain](../../formal/Tarn/Surface/ArrPlain.lean) connects its result
to the kernel. A logical array remains an ordinary Lean array.
Physical addresses enter later in [memory layout](memory.md).

A closed literal can be shared within its scope.
A literal with runtime fields requires writes to a new array.
`Array.replicate` describes a fresh allocation even for constant
arguments. A helper may return a newly allocated array or a result
that depends on a borrowed input.

For a dynamic allocation, establish a length below `2^32` on the
path reaching it. A guard inside one branch does not constrain the
other branch. Array size can survive updates even when the elements
change. A proof of a valid index can remove a runtime guard.

### Scheduling imperative programs

`Ap.scheduleFns` visits callees before callers. Each scheduled body adds
one effect flag for requirements, fresh allocations or calls that may have
either effect. `Ap.schedule` uses these flags to select guards. The proof
works for any table of flags and any interpretation of calls.

- `Ap.consumerJoin` moves final word reads into both branches of a choice
  between fresh arrays or a read-only hash choice. Only words cross the join.
- `Ap.guardArms` uses one zero-or-one-turn loop when an arm already returns
  the initial state. Otherwise it saves the test and runs complementary
  loops. An array that supplies state need not also occupy a capture slot.
- A straight-line turn can reuse a zero buffer of invariant length. The
  loop carries the buffer in an extra state slot and clears the cells it
  wrote before returning. The pass rejects a layout if a later binding
  could change a saved index.
- An early exit that already guards the remaining stores can keep its
  original join. The internal test-only option `tarn.directJoins` keeps
  joins intact for exactly two `tests/array` fixtures, `Arr.Functions.sortUnique`
  and `Arr.Workspace.oddTotals`. They exercise the region checker's
  conditional-store rules in `Check.lean`. Keep `tarn.directJoins` out of
  user-facing contract options.

The passes check slot mappings as they go. A nested loop has its own
numbering and countdown. If the mapping cannot account for a read, the
pass leaves that rewrite out. `Ap.schedule_sound` preserves `Ap.run` for
continuations that observe the values returned by the program
(`Ap.Schedule.Observes`). A continuation that inspects private slots or
variable numbers could distinguish the two layouts. Entry words, packed
frame results and the break bit plus loop state all satisfy this condition.
`Ap.scheduleFns_sound` gives equality of `afnsOf` for all result masks.

`f.link` relates the original entry `f.raw` and its helpers to the source.
Evaluation proposes literals. For each changed component the kernel checks
a separate equation by reflexivity, with a budget of 300,000 heartbeats.

| Equation | Checked equality |
| --- | --- |
| `f.scheduleFnsEq` | `f.fns = Ap.scheduleFns direct f.rawFns` |
| `f.scheduleEq` | `q = Ap.schedule direct (Ap.effectsOf f.fns) 0 f.raw` |

Here `q` is `f.beforeThin` for an entry with wide captures and `f.body`
otherwise. Unchanged components reuse their original definitions. The
driver composes `scheduleRun` and `scheduleFnsRun` with the source equation.

### Removing loop captures

[ApPass](../../formal/Tarn/Surface/ApPass.lean) operates on `Ap` values.
A loop runs its turn in a fresh frame. Only the returned state crosses
back to the caller. `Ap.thin` removes unused array captures from wide
loops and redirects reads in the turn. It leaves local slot numbers
alone. If a write could overwrite the capture interval or a read would
change meaning, it keeps the original layout.

An `if` that changes an array becomes a loop of one turn at most (`guardArms`).
What its state starts from, a word or an array, is read in the state and is no
capture. That holds for one turn only: a loop of more has changed it by then.

For an entry with a wide loop, the driver runs `Ap.thin` on `f.beforeThin`.
The kernel checks
`f.thinEq : f.body = Ap.thin f.beforeThin` by definitional equality.
Keeping this check separate frees the reduction cache before checking
the compiled body. The driver uses
`Ap.thin_sound` once to relate `f.body` to that input for any continuation.
The theorem concerns `Ap.run`. The reader still proves `Ap.checked` for
the final body, and bytecode verification remains a separate obligation.
[ApPassTest](../../formal/Test/ApPassTest.lean) checks the pass layouts, the axioms
of the soundness theorems and complete `plain_kernel` declarations.

## Library refinements

[Library](../../formal/Tarn/Surface/Library.lean) uses a dedicated set of
equations and discharge facts. It submits the proposed replacement
and equality together. An implementation that requires reduced inputs
must obtain those bounds before the equation can apply.

A message saying `no applicable library equations` can be correct.
Check the actual guards, call arguments and available equations.
The selected refinement marker belongs to the winning build.
The public statement must keep the specification entry.

## Diagnostics and tests

Inspect the first unsupported expression or failed check.
A position reconstructed from an expanded term can refer to the
handler, a helper or its call site. Compare `tarn audit --expanded` with the
original file before changing a guard.

| Symptom | First check |
| --- | --- |
| No entry | Manifest entry name and imported annotations |
| Wrong result width | ABI declaration and flattening order |
| Unsafe failure arm | Raw `none` handler and propagated error |
| Allocation bound | Dominating comparison and strictness |
| Unrecognized helper | Argument shapes and retained frame settings |
| Large term | Expansion, repeated helper bodies and loop form |

Use [ReadTest](../../formal/Test/ReadTest.lean) for a reader regression.
For a project failure include a minimal manifest and the entry.
Preserve both the accepted variant and the expected diagnostic.
Changing a resource limit can help distinguish elaboration cost
from an unsupported source operation.
