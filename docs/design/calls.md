# Functions and call boundaries

Three operations can look like a source-level call.
They carry different state and need different evidence.

| Mechanism | Where execution continues | Evidence |
| --- | --- | --- |
| Local frame | Same runtime and memory | Stack and memory contract |
| Satellite | New STATICCALL frame | Code pin, request and response |
| Precompile | Chain operation | Address, input bytes, output and status |

An inlined definition introduces no runtime call boundary.
The proof still needs the right substitution for every argument.

## Bodies and parameters

A kernel orders bodies so a definition can use earlier bodies.
`loopsBelow` supplies that prefix. A body's loop interpretation takes
state and a count. Its function interpretation applies the body to
arguments. `callEnv` binds the parameters and `applied` gives the result.

A node can name one component of a multi-result call.
Results of the same invocation must agree about the callee and actual
arguments. Matching arity alone cannot identify the invocation.

The [reader](reader.md) can retain a helper marked `@[plain_fn]`.
A retained body can serve many call sites, including a call inside a
turn. A project can also compare placements with the helper expanded.

## The local convention

[Call](../../formal/Adder/Proof/Call.lean) establishes the following contract.

A function is a body of the kernel, and its code is laid out once. A call
puts the arguments and a return address on the stack and jumps to its
entry. Its last instruction jumps to that address, which is a word of the
stack and no literal. So the function's code is checked once, with only
its own slots of the stack known: the arguments and the return address
are its parameters, and the checker ends at a JUMP whose target is exactly
the return address (`retOk`). What lies under those slots is the
caller's, and no instruction reaches under the slots it is given
(`execI_under`), so what the function does it does with anything under it.

`FnCode` is what that gives, as a statement about the code alone: from the
entry, with the arguments and a return address that is a JUMPDEST in their
slots, the code comes to that address with the results in theirs, the
rest of the stack as it was, and memory as it was outside the region the
function may write. `fn_code` proves it from the check of the body, each
piece of which adds writes only in that region (`Frame.lean`). `call_to`
is the rule at a call: the tags above the JUMP are the arguments, each
exactly a node, and a literal return address. After it the results are
`wcall` nodes, and of memory the caller remembers what it did, under a
write no longer known over each stretch of the region (`gone`): a write
the function may have run over is hidden and not dropped, so that no
older write shows again.

## Checking the caller

1. Locate the callee's entry and the return JUMPDEST.
2. Check the argument slots against the exact input nodes.
3. Preserve the stack prefix outside the callee's visible slots.
4. Apply the function proof with this continuation.
5. Interpret each returned slot as the corresponding result node.
6. Restore only justified facts about caller memory.

`paramFree` keeps the return address out of the function's data.
`retOk` checks the final jump. The return destination is a parameter
inside the callee and a concrete address at the call site.
This distinction allows one proof for multiple callers.

A branch in a function can share a continuation at its join.
A loop can hide a return address underneath its state.
Check the final stack height even when a branch produces no values.
[Control flow](control-flow.md) describes the continuation rules.

## Memory effects

The footprint includes every nested call. `regionSub` justifies a
callee's footprint within the enclosing one. A branch that writes
to scratch contributes to the possible footprint even if the current
workload misses it.

`Kept` states the preservation property outside the footprint.
Inside it, a caller must justify any replacement facts explicitly.
See [memory](memory.md) for masking and the danger of exposing older
writes. A useful regression places two hashes on opposite sides of a
call and changes only an overlapping byte.

## Results written at a destination

Some helpers supply consecutive parts of a hash.
Passing a destination can remove the need to put every result on the
stack at once. The helper still denotes the same source values.

- A base parameter describes the destination and allowed bounds.
- `Place.past` names writes relative to that parameter.
- `Span` and `spanAt` describe the affected region for concrete arguments.
- `landed` describes which result bytes are known at the return.
- `landOk` checks the facts the caller claims about those bytes.

The caller supplies a permitted address. The callee must preserve
memory outside its declared region for every permitted base.
A final whole-word store can extend past a short hash part.
Schedule a following short suffix after that store if necessary.

Test an address just outside the bounds, a one-byte displacement,
a shortened footprint and a caller claiming a different result.
[tests/control](../../tests/control) includes `landThen` and `landIn`.

## Array helpers

An array argument has a logical value and physical storage.
A helper can preserve it, update a region, borrow a result or return
a fresh allocation. The result convention determines which storage
must survive the continuation.

Check the incoming scratch cursor before placing private arrays.
A nested call can need both the parent's original input and a new
output. Reusing the same buffer requires a liveness argument.

For a staged transfer, check the length prefix, word alignment,
source and destination bounds and the restoring permutation.
[GenHandoff](../../formal/Adder/Gen/GenHandoff.lean) handles operations
between transfers. [ArrLoop](../../formal/Adder/Proof/ArrLoop.lean) handles
the transition between array views and the accompanying bounds.

## Satellite endpoints

The [partitioner](auto-partitioning.md) can replace a local edge with
a dense request and a STATICCALL. The endpoint runs with zero value,
fresh memory and the same chain. An ordinary calldata offset in a
helper can now refer to a different byte.

The proof must show agreement for the inputs the helper observes.
A bounded calldata window can be copied at the original offset where
the protocol allows it. A helper needing the original call value
cannot blindly use the satellite's value.

For an array transform the length and element order are part of the
protocol. The caller writes the returned bytes into the designated
region. Neighboring live regions must survive.

A replicated leaf has local copies in multiple modules.
A remote route has an endpoint and one or more callers.
Read `bundle.json` and compare it with the generated statements.
The premises name exact code bytes for dependencies at execution time.

## Precompile calls

[Precompiles](../../formal/Adder/Precompiles.lean) exposes wrappers
for the [recognized operations](language.md#precompiles).
Check input representation and output width before reading a limb.
A successful call returning zero and a failed call are distinct.

The normal failure branch propagates a revert.
`Precompiles.tryWord` allows a local fallback on that request alone.
Review the behavior under a caller-induced subcall gas shortage.
A successful outer call can still contain a failed STATICCALL.

For multi-method projects, test a route that invokes the precompile
and a route that must avoid it. Compare traces as well as outputs.
See [testing](testing.md) for the limits of the local Lean oracle.
