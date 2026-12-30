# Lean surface DSL and checked bounds

The [starter](../../src/project/Main.lean) is a complete
nonpayable contract. The [user guide](../user-guide.md) includes a
two-route example, slices, errors and an array loop.

[PreludeSpec](../../formal/Tarn/Surface/PreludeSpec.lean) contains the ordinary
definitions used by generated code. [Prelude](../../formal/Tarn/Prelude.lean)
provides syntax and elaboration. Inspect the result with `tarn audit --expanded`.
See [reader](reader.md) for the source equation and [language](language.md)
for precompile failure and word semantics.

## From a definition to a proof

1. `contract [add "add(uint256 a, uint256 b)(uint256 result)"]` records the fully
   qualified declaration and signature in a persistent Lean environment
   extension. Only modules imported by the entry participate. Importing a
   module with annotated definitions exposes those routes too. Selectors
   use Ethereum Keccak-256 over the function name and canonical input
   types. The project driver independently checks selectors and head widths.
2. The generated Export or Planned module calls `exportContract`. Without
   annotations it returns the manifest entry unchanged. Otherwise it
   generates a transparent `<entry>.entry : Tarn.Call → Tarn.May (List Nat)`.
   The manifest entry defaults to `contract`. The wrapper rejects duplicate
   selectors and checks each result against its own signature.
3. `dispatchMay!` checks the selector, call value and minimum head length.
   Each static input is one `argWord`. An optional `[CallCtx]` or leading
   `Call` receives the original call. `abiBytes` and `abiUintArray` check offsets, alignment
   and available padded data. The dispatcher also keeps every dynamic
   offset beyond the complete head. A slice holds the absolute byte
   offset and the number of bytes or array elements. The handler is
   responsible for individual accesses within that slice.
4. The wrapper binds a successful result once and flattens words, products
   and static word records in declaration order. A `May` failure preserves
   the exact payload. Mixed widths and dynamic results
   use a [checked dynamic exit](../user-guide.md#mix-static-and-dynamic-results). The generated
   `<entry>.entry.response` describes the observable outcome, including
   padding. A typed `Bool` becomes 0 or 1. Contracts returning plain words
   remain responsible for narrower ABI ranges.
5. The reader reifies the wrapper. The generated kernel equation, bytecode
   checker and final statement use that same definition. For the starter,
   Lean checks the following proposition, including malformed calls.

```lean
∀ (cd : Tarn.Tx.TxCall) (own : Tarn.Tx.Own),
  Tarn.EVM.Runs cd own Verified.code (Tarn.EVM.ended own (Tarn.Outcome.of (add.entry cd.toCall)))
```

The proof relates the concrete runtime to the generated Lean entry under
Tarn's EVM model. The ABI description and its agreement with the
author's intended interface are reviewable separately. Fuzzing uses the
same entry and tests the encoding against revm. The Solidity constructor
returns the verified runtime.

## Scoped syntax

Opening `Tarn.Prelude` enables `zeros n`, `a[i] := v` and indexing without
a bound proof for `Array Nat`. These elaborate to the existing replicate,
set! and getElem! operations. For other collections the elaborator calls
ordinary `getElem` with Lean's index tactic. The contract model reads zero
and leaves the array unchanged on out-of-range access. Add a requirement
to make an out-of-range call revert. `error! BadLength()` defines the word
`0x5aed9cff` by hashing the signature during elaboration. The guard
`requireErr!` uses that word as the revert selector.

## Why a guard suffices

The reader sees the **failure** test in a requirement. If the word
`wlt n K` did not equal zero, then `n < K`. If
`wiszero (wlt K n)` did not equal zero, then `n ≤ K`. The proof
`fails_sound` reduces both shapes to the existing condition semantics.
Only in-scope bindings are refined. A guard local to an unselected
branch cannot justify a subsequent unconditional allocation.

The bound on a natural is inclusive. Word operations admit limits from
their definitions. OR and XOR require both operands below 2²⁵⁶. MOD
uses the smaller available bound and is zero when the divisor is zero.
Byte extraction gives at most 255. Comparisons give at most 1. Hash and
precompile outputs fit one word. An arbitrary element read can still be
an unbounded natural.

Each compiled exit carries one fit bit per returned **word**, skipping
arrays. A set bit proves that the corresponding result is below 2²⁵⁶.
A join intersects both masks. A kept call takes the mask proved for its
callee, independently of the concrete caller's inputs. The soundness and
frame theorems transport these facts alongside output equality. Unknown
siblings stay unknown. Loops retain their existing invariant check.

The region allocator also needs lengths below 2³². A strict constant cap
may be 2³², while an inclusive cap must be smaller. The proof generator
uses the successful LT fact or its false reverse comparison to discharge
this obligation. For a size observed after stores, the rewrite checker
uses preservation of length and a word bound before reusing the original
calldata count.

## Locations and resource limits

When `Ap.checked` refuses a program, `explainApFailure` walks the same
bindings, captures, branches and frame summaries. It reports the offending
allocation or indexed loop, or a potentially reverting loop under a branch.
The CLI matches occurrences against parsed syntax, follows inlined
applications and reports the user line and a fix. Scheduling and macro
expansion can change occurrence counts, so these locations are best
effort. Diagnostic replay has no role in accepting proofs.

The generated Lake libraries and export commands use 64,000,000 heartbeats and
a recursion limit of 65,536. Lean's kernel may use 200 million heartbeats for
each equation of the reader (`addWithin` in `Surface/Read/Link.lean`). Each
equation is checked in a thread of its own, so the count does not depend on what
came before, on the machine or on its load. Source files need no option
declarations.

## Regression checks

`make check` exercises bounds with unknown siblings and standard indexing
on lists and byte arrays. `make check-smoke` runs isolated project checks
in parallel, including Forge deployment and source diagnostics.
Set `FOUNDRY_SOLC` to a compatible local compiler for offline execution.
