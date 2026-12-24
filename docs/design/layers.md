# Evidence from source to runtime

There are two questions for every compiled artifact.

1. Does the selected bytecode implement the lowered computation?
2. Does that computation implement the source kernel?

The proofs meet at a concrete intermediate representation.
Scalar and array artifacts use different representations.
The [reader](reader.md) supplies a further equation from the source
kernel to the user's Lean function.

## Read the artifact family

| File | Contents |
| --- | --- |
| `.hex` | Exact runtime bytes |
| `.ir` | Scalar kernel of words |
| `.facts` | Scalar refinement premises |
| `.wit` | Straight-line witness |
| `.plan` | Structured control and witness information |
| `.low` | Array lowering information |
| `.rewrite` | Evidence for a selected graph rewrite |
| `.gas` | Cost model for comparison with execution |

Use the files selected together. A plan or a fact index from another
layout can refer to a different node even at the same numeric position.

## Scalar lower check

[Check](../../formal/Tarn/Check.lean) evaluates instructions over tags.
[Sound](../../formal/Tarn/Proof/Sound.lean) proves the connection to execution.

A tag describes a word as
a literal or the value of a kernel node within a bound. An instruction that
computes a node takes that node from the witness. The checker only confirms the
claim against the node's definition, so each step is a local lookup.

`graphOk` and `tableOk` connect trie lookups to the actual graph and
code. A literal inside PUSH data cannot be treated as an independent
opcode. A segment ends with a state the next proof can use.

The witness names the result of a computation. The checker confirms
its operands and operation. A branch requires evidence about its test.
A return requires the actual bytes in memory. See [control flow](control-flow.md)
and [memory](memory.md) for the state transitions.

## Scalar upper check

Before code is laid out, the optimizer lowers a kernel to one whose nodes are
calldata words, numbers and the EVM's own instructions (`op`): a field
product becomes a MULMOD by p, a sum whose operands leave room becomes a
plain ADD, and so on. The lower check (`Check.lean`, `Sound.lean`) then says
the bytecode computes that kernel of words exactly. `Refine.lean` relates the
word computation to the source without referring to bytecode.

The certificate is a numbered list of facts. A fact says how one node of the
lowered kernel stands for the source: its tag, read over the source kernel's
nodes, describes that node's value, as a tag describes a word on the stack.
Each fact names the earlier facts it rests on and must follow from them by
one local rule, so the facts are checked one by one, in any number of pieces.

A congruence and a bound can be enough for intermediate arithmetic.
An exact word needs the corresponding equality.
For example, a sum below `2^256` can use ADD without losing bits.
Reading that sum as a canonical residue can still require MOD.

The checker can validate several facts about the same lowered node.
Output and requirement references select the appropriate facts.
`refine_outs` joins successful word results and `refine_outcome`
accounts for failures.

## Sharing and equations

The source graph preserves original node identities.
The optimizer can lower a shared copy. [words.rs](../../src/words.rs)
records how to interpret it relative to the original source.

A linear form represents a sum of source nodes with coefficients.
Equations can use source definitions to justify a regrouping.
The generated proof recomputes the claimed relations.
A product of two unrelated symbolic terms requires its own evidence.

An optional hint graph supplies an alternative implementation of
straight-line modular arithmetic. [hint.rs](../../src/hint.rs) attempts
to produce the correspondence. An external hint cannot change the
target theorem. If the evidence fails, inspect the first unsupported
equation before changing the layout strategy.

## Folded word offsets

Successive additions or subtractions of constants on a word can collapse
into a single offset. This is useful for a loop expanded several turns
at a time. The pointer advances once and intermediate accesses use
constant displacements.

`peel` follows the source steps. `foldOk` checks the base and the
combined displacement modulo the word size. The final fact identifies
the exact word. The lower layer still checks the emitted ADD or SUB.
A wrong base and a wrong displacement need separate negative cases.

## Loop relations

The source can carry residues and exact words together.
The scalar lowered kernel carries words. `CompRel` describes the
relationship for each component. The count must agree exactly.

1. Check the initial state against the component bounds.
2. Give the body the invariant and the remaining count.
3. Check the next values against the same relation.
4. Match requirements and stopping behavior.
5. Apply the relation at the exit for every possible count.

A highly representative benchmark count cannot replace induction.
The relation must cover zero iterations and early termination too.

## Array lowering

[GenArr](../../formal/Tarn/Gen/GenArr.lean) uses a different intermediate
representation.

The generated file's checks are two layers: those of `Region.lean`
and `ArrLoop.lean`, of the code against the copy, and those of
`RefineArr.lean`, of the copy against the kernel. There is no kernel of
words between.

[RefineArr](../../formal/Tarn/Proof/RefineArr.lean) maps positions between
the two kernels.

The two are kernels of `Kernel.lean` over the same bodies by number. The
optimizer lowers a copy of the source with equal nodes shared, and the
certificate is a map: for each source node that the copy kept, the node of
the copy it is. A source node passes where the copy's node is the same node
under the map (`sentOk`), so two source nodes that are written alike are one
node of the copy. Further cases include the following.

- an array that a loop of the copy takes and every turn leaves as it was is,
  after the loop, the array before it (`rootOf`, `keepOkA`): the source
  reads it by the name it had, the copy as what the loop left
- a choice whose other side is a choice that ends in the same array is one
  choice under both tests (`mergeOk`): `aite c a (aite d b a)` is
  `aite (and (iszero c) d) b a`
- a choice with its sides exchanged under the test that is zero where the
  source's is not is the source's (`swapOk`): the copy stores on the side
  its test holds, which is where the checker of the code follows a store
- a loop that fills an array just made with words of the call's data,
  one after another from an offset, is the copy's `acopy` of that array
  (`copyOk`), where its body is one that copies (`copyOkB`): the
  certificate names each such body with its offset, and a loop is read
  so only by a body checked before it (`Keeps.level`).

## Bounds and rewrites

The bounds in [Facts](../../formal/Tarn/Proof/Facts.lean) justify operations
such as an array load with its index test removed. The optimizer can
search for a certificate. Lean checks its premises on the current path.
A proof that assumes a fact from a different branch is invalid.

[Rewrite](../../formal/Tarn/Proof/Rewrite.lean) checks a graph transformation
before lowering. Each mapped position must preserve the observed value
and failure. An assumption on a loop counter needs a checked loop entry.
Inlining also needs the actual arguments of the specific call.

Source-level library refinements use proved Lean equalities.
Keep this step separate from a graph rewrite and from the choice of
stack order. Each step establishes a different relationship.

## What can fail

- A bad opcode table breaks the link to the actual bytes.
- A stale witness can describe the wrong operands.
- A wrong bound can invalidate an otherwise plausible arithmetic step.
- A rewrite can preserve returned values but change revert data.
- A correct computation can implement an unintended ABI wrapper.

Use [kernel checking](kernel-check.md) to locate a failed declaration.
Use `tarn audit --expanded` to review the original entry and [testing](testing.md)
to choose a targeted counterexample.
