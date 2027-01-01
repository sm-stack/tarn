# Checking generated proofs in Lean

Lean v4.36.0 checks a concrete artifact by evaluating many small
propositions. A generator can choose their order, names and module
boundaries. The kernel must still verify the terms connecting them
to the theorem about the entry.

## Proof inputs

[parts.rs](../../src/project/parts.rs) builds the shared data, sibling
checks and join for each ordered witness. Packed contracts have one
such proof for the flat program and one per executable page.

| Module | Role |
| --- | --- |
| [Reader](../../formal/Tarn/Tx/Reader.lean) | Source and loop equations |
| [Generate](../../formal/Tarn/Tx/Generate.lean) | Witness discovery and data declarations |
| [Following](../../formal/Tarn/Tx/Following.lean) | Buffer and control-flow equivalence |
| [Segments](../../formal/Tarn/Tx/Segments.lean) | Sibling checks and composition |
| [PageSegments](../../formal/Tarn/Tx/PageSegments.lean) | Packed transfer and page proofs |

Read [layers](layers.md) for the logical separation between execution
and refinement. Module splitting only changes the organization of the
evidence.

## Keep evaluations local

A generated `decide +kernel` reduces a closed check.
Its resource cost depends on the largest reduction and how many
reductions remain live at once. Avoid an evaluation over an entire
large runtime.

1. Decode the actual bytes and establish the instruction table.
2. Tie graph lookups to the graph being interpreted.
3. Check a bounded segment from a stated start to a stated end.
4. Establish the next continuation independently.
5. Compose with proved rules such as `seg_sound`.
6. Check the refinement facts and the source equation.

The generator can run the checker to discover intermediate states.
The proof must establish them again.
Keep lookups in tries with `graphOk` and `tableOk` establishing
agreement with the original lists.

## Data and reduction

Large numerals are cheaper to pass by name than to expose repeatedly
to elaboration. `bytesOf` uses a length as well as a number.
A lost leading zero changes the runtime even when the numeral is equal.

- Keep large definitions behind stable names and use syntactically
  matching theorem types.
- Use structural recursion for functions evaluated by the kernel.
- Use boolean operations and `cond` in hot paths where possible.
- Keep a lookup inside a match when its result controls reduction.
- Build an index by its recursor, as `index` of
  [Graph](../../formal/Tarn/Tx/Graph.lean) does. `match` and structural
  recursion cost several steps for each element, and a `csimp` lemma gives the
  compiler the plain function.
- Prove a trie to be of its list once and pass the theorem on. Every
  declaration that builds the trie again holds it again.
- State the step from `bind (pure v) k` to `k v` in a proof about calls in a
  row. Left to conversion, the kernel compares the two chains one call out of
  line, and every call doubles that work before it fails.
- Use `kernel_rfl` where the equality follows by reduction of a large
  definition and elaboration would unfold it unnecessarily.

`Gen.tablePiece` sets a 1,024-byte target for table pieces.
`pieceOk` checks a stretch and `tableOk_split` joins it to the rest.
Break at instruction boundaries. The joined theorem covers the table
used by the checker.

Scalar fact coverage uses pieces of up to 400 facts.
Straight witnesses also use bounded segments. A structured plan
can have boundaries forced by a branch or loop before the limit.
For larger generated code, `Elab.async false` limits simultaneous
work within a file.

## Splitting files

The project driver defaults to splitting at 24 segments or 4,096
runtime bytes. `proof_split_segments` changes the segment threshold.
Bundles use multiple modules. A non-bundle scalar proof above 200
segments or 8,192 bytes takes the tree path.

`Artifact.modules` lists generated modules and ends with `Artifact`.
The driver validates names and checks dependencies.
Keep a private trie forest and its root together.
A wave of independent checks can import a common parent.
Transport lemmas depend on the checks they use.

A large continuation can have thousands of nested binders.
[TurnProof](../../formal/Tarn/Proof/TurnProof.lean) limits elaboration
information retained for intermediate contexts.
An elaboration optimization must leave the same proof obligations.

## Audit and replay

A verified project includes `Statements.lean` with the concrete code
and `Verified.bytecode`. Read its quantifiers, outcome and any pins.
Check the exact axiom guard and both tamper cases.

`Verified.copies` (one more for each satellite) evaluates `copiesKnown` over
the whole code: one pass with a strict `match` at each step, and one theorem
for each code, so that no check holds the terms of two. On the three codes of
Ziren, 48,233 bytes when this was measured, that took 1,799 MB, against
2,685 MB in one theorem.

A theorem that states `EVM.Runs` of a large entry goes under
`seal Tarn.EVM.Runs in`. `Runs` matches on the run it is given, so the
elaborator would otherwise evaluate the entry to see whether the statement is
a function type.

[Audit](../../src/project/audit.rs) compares supplied bytes and checks
the compiled theorem type against the intended statement.
It checks the pinned sources and performs a lexical scan. It also
queries the transitive axioms of `Verified.bytecode` during replay and
requires exactly `[propext, Quot.sound]`.

Lean 4.36 takes one `--fresh` target.
The normal audit uses `leanchecker --fresh AuditReplay` to replay the
import closure. The test-only `--test-reuse-lib` path names project
modules explicitly and reuses the prebuilt library.
Report which replay mode produced a result.

## Failure triage

| Observation | Inspect |
| --- | --- |
| Wrong literal length | Decoded bytes, zero prefix and selected output |
| Failed table piece | Offset, immediate width and piece boundary |
| Failed segment | Start state, witness index and decoded instruction |
| Failed join | Incoming tags, branch facts and remembered writes |
| Failed refinement | Original node numbering, bounds and rewrite evidence |
| Missing module | Manifest, imports and dependency order |
| Replay disagreement | Source revision, statement and compiled declarations |

Regenerate from the selected artifacts after correcting the cause.
Do not hand-edit generated proofs or relax the checker to accept an
incorrect witness. See [testing](testing.md) for regression coverage.

## Grouping independent equations

[Resume](../../formal/Tarn/Tx/Resume.lean) checks up to four equations in
one declaration with `kernel_all`. A right-nested conjunction of reflexivity
proofs lets the kernel share reductions. Each member contributes its full
heartbeat allowance and scheduling weight. If the conjunction fails, the
generator retries members individually to name the failing equation.

[Segments](../../formal/Tarn/Tx/Segments.lean) batches guards, steps, spans,
hops and each flow predicate separately. Steps have a tighter cap of three
to bound peak memory. The three checks of one loop head
stay together. Long walks and continuation checks keep their own cache.
A singleton uses `kernel_rfl`. At the join, `kernel_part` projects the
original proposition directly from the group type. Saved paths replay these
projections before their consumers. No member proof is an input to another
check in the same group.

## Literal indexes for open buffers

For large buffered entries, the generator checks that indexing the source
and lowered node lists produces exactly the proposed tries. These two graph
jobs follow the path jobs. The existing graph validity proofs supply the
lengths, and the operand map already has its own index equation. Each
returning account uses its own tables.

[Parts](../../formal/Tarn/Tx/Parts.lean) defines buffer checks over those
literals and proves that they yield the original equations. A sibling can
check a guard, step or span directly against the tables. At the join, the
`Indexed` proofs restore each original `Part` declaration before the path
uses it. A mismatched literal fails either the index equation or the check
itself. List scans still use the original lists. Small entries without
materialized tables use the original checks throughout.

On wide graphs, a multi-step buffer walk can retain both indexes for the
whole reduction. Discovery keeps the state after the first stride. Two
equations check the stride and the remaining walk against that same state.
`Grow.walks_cons` recovers the original walk theorem. The two checks share
the original scheduling weight.
