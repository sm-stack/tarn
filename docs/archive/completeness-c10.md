# Stage c-10 implementation and verification

The reference revision is `55f6ba9`. Measurements below use the projects in
`examples/highlevel/c10` and their manifest inputs. Gas is measured by revm.
The tests use `--fast --verify-ir -j 1` except for the two optimization
experiments, `bundle` and `affine`, which run the candidate competition.

## 1. Stack pressure and frame memory

Both scalar and array emission first try the ordinary layout. After a stack
arrangement failure they share a retry with 15 resident words, then 12,
deep operands and bounded joins. A wider layout can compete on price. A
shallow scalar development build also retries the ordinary search with a
larger move budget before paying for spills.

The optional scalar pressure search runs after a usable layout exists.
Giving this second search its own spill retry let a 698 B dispatcher
win on successful calls while moving calculations before the first
revert. In the f6 regression, truncated words and invalid offsets each
cost 463 gas. Reserving fallback for the primary scalar search restores
the 1,039 B dispatcher and 421 gas on both inputs. The optimized return
test also checks all 22 other input budgets and rejects four mutations
of the dynamic exit.

`MemoryMap` lays out the callee first. Its high-water mark bounds the
caller's spill area from below. Permanent spills, feeds, loop tables, the
constant pool, parked words and transient slots have distinct lifetimes.
An internal jump needs no spill save or restore. At a deep permutation the
scheduler keeps a common stack prefix where possible, pops dead words,
and stores live suffix words from the top. It rebuilds the suffix with
short duplicates, literals and loads. The same escape applies to loop
entry, oversized operand lists and reconciliation at joins.

The proof generator reconstructs memory views across turns and calls.
Literal reload offsets and possible writes prune candidates. The checker
still checks the chosen tags on incoming edges. Scalar exiting loops use
`loop_leaves_in`, `turnJump_in` and `Aside` to pass the caller's preserved
memory through the continuation.

| Fixture | Pressure and control | Runtime | Gas by input |
|---|---|---:|---|
| stress | 24 arguments, two shared functions, four calls, join | 1,041 B | 3,636 on either path |
| heapstress | 24 arguments and a live heap array across both shared frames | 1,155 B | 3,733 on either path |
| live | 21 mutable words, join, break, throw | 1,157 B | 4,382 / 2,369 / 1,481 / 579 |
| heaplive | Same loop with a live heap array | 1,296 B | 5,009 / 2,611 / 1,584 / 601 |

Loop inputs select four turns, one turn, immediate break and revert with
byte `07`, in order. The standalone permutation test compares every output
word after reversing 21, 32, 64, 255 and 1,000 words in revm. The 1,000
case tests the primitive. The largest verified shared call here has 24
arguments. EVM stack space is still needed for pushed addresses and
temporaries, so this does not establish compilation for every possible
layout at the 1,024-word limit.

## 2. Shared frames and failures

The reader flattens products and records in field order. A Boolean is a
word, and an option carries its presence flag followed by its payload.
The source link reconstructs the input and output types. A call can
leave unrelated arrays in the caller. Array materialization and flattening
now use the same whole-reader test before treating an update as conditional.

An explicitly shared raising helper uses the array kernel. The compiler
keeps its ordered requirements and a call projection even when only
failure is observed. `ArrPlain` links the source to that call. `ArrLoop`
and `GenArr` discharge the success continuation or the callee's direct
revert. The partitioner keeps these frames local. Calls on guarded arms
that may raise still inline. Conditional shared-call requirements
(`ranIf`) remain an open extension.

The `frames` fixture has two calls to one 41-byte `step` body. The runtime
is 100 B against 116 B with the body inlined, saving 16 B. The shared
success case costs 265 gas against 202 inlined. The two failure cases
cost 105 gas with empty data and 140 gas with `0x09bde339`.
The `flags` fixture passes a Boolean and an optional word, feeds the first
result into a second call and exercises failure at each call.

Removing the forced inlining setting from the broadcaster reproduction
exposed the 367/365 requirement mismatch in `GenArr`. A branch can test
only the selected operand of a choice. After proving that test the
generator now retains the original requirement when `knowsOk` reestablishes
it. The 5,872-byte broadcaster verified and audited through 11 proof
modules with two tamper checks and kernel replay.

## 3. Satellite placement and expansion

With a module or proof cap and automatic splitting enabled, the reader
can factor a straight-line helper over multiple arrays. The caller reads
input elements and lengths, calls a word-only payload with those values
and the scalar parameters, then applies the returned index/value pairs in
source order. Scalar outputs travel in the same reply. The source link
checks the composed program. The existing word satellite proof checks
the remote call. The one-array transform protocol is unchanged.

| Fixture | Inputs and results | Main | Satellite | Gas |
|---|---|---:|---:|---:|
| consumer | Two arrays and a scalar to one scalar | 183 B | 235 B | 3,568 |
| multi | Two arrays and a scalar to a scalar and two updated arrays | 277 B | 270 B | 3,909 |

Both traces execute one `STATICCALL` to a satellite containing
`combine.payload`. This factoring applies to reads of the original
versions at argument or literal indices. It needs at most 15 transmitted
inputs and 16 distinct result words. Closed frames, loop-carried reads
and reads of updated versions are outside this optimization. It does
not implement a general packet carrying arbitrary array regions in
`SatelliteArray` and `GenBundle`.

After selecting the partition, the optimizer searches up to three
counted leaf loops in measured hot frames of eligible region graphs.
Every containing module needs at least 2,048 bytes of EIP-170 room.
It preflights expansion choices 1, 2 and 4, checks the candidate layout,
and requires an improvement with no individual workload gas increase.
For `bundle`, gas went from 4,782 to 4,696 at factor two and 4,352 at
factor four. The winning main and satellite are 205 B and 135 B.

## 4. Dynamic ABI results

The dispatcher computes Solidity head offsets and lengths. The paired
exit in `DynamicReturn` copies two independent calldata slices, inserting
the second length after the first padded payload. It clears the padding
even when scratch or calldata contains nonzero trailing bytes. Lengths
must be below 2^248 bytes or 2^243 words before scaling.

For a computed `Array Word` or `Array U256` the reader projects the size
and a bounded sequence of checked element reads into output slots.
Only the live prefix is returned. Set `set_option adder.returnWords 8`
in the project source to select the default capacity explicitly. Increasing
the capacity increases code size and proof work. A longer result reverts
with empty data. A heap array can accompany static words. Mixing it with
another dynamic tail and returning more than two slices are unsupported. The `heap10`
project sets a capacity of ten and returns a type alias for an array.
Its ten-element case uses 1,335 gas. The eleven-element case reverts
in 1,162 gas.

The Solidity tests use the generated interface and deployment code.
They cover square vectors of length 0 through 8, a tagged vector with
word wraparound, tagged byte strings of lengths 0 through 65, two empty
strings and a 1,025/513-byte pair. Raw returndata for pairs is compared
to Solidity's `abi.encode`. With the runtime loaded on local Anvil,
`cast call` decoded `[]`, `[0,1,4]`, `(0x01,0x0203)`, `(42,0x123456)`
and `(17,[17,18,19])`.

## 5. Branchless selection and bounds

Masking now follows dependencies of guarded accesses and preserves the
branch witnessing each guard. Independent pure choices in the same turn
remain eligible. The `branchless` test compares ordinary `if` against
manual `choose` byte for byte. Both runtimes measure 75 B and 2,112 gas
for the 32-turn sample, with no `FORK` in the body.

The affine bound search handles sums, constant scaling on either side
and bounded variable shifts. `Why.shlBound` checks the shift ceiling
against earlier facts. `Cert.over` remaps those references when combining
certificates. The kernel tests reject missing and insufficient evidence.
For `7 + 3 * (g <<< (cd 0 &&& 2))` with 43 turns, the largest possible
index is 511. The checked version measured 96 B and 4,854 gas. The
certified optimized version measured 87 B and 4,111 gas.

## Verification

`make test` passed 295 active tests with 25 opt-in tests ignored by Cargo.
The c-10 regression drives 13 projects, including both capacity tests
and both multi-frame stress cases. It checks the IR, profiles manifest
vectors in revm, and requires verification with two tamper checks plus
a successful audit and kernel replay for each project. The existing gas
and byte budgets in `src/regression/gas.json` are unchanged.

The showcase audit matched all 11,046 bytes of the ten-module proof.
The runtime SHA-256 is
`22f08366c26bec5c695a85302553de35a1a08e774a899941520d30a3ab9c3d35`.
Running `forge test --root .` from the showcase passed all four tests.
The array limit test in `heap10` is independent of the explicit source
guard in `squares`.

`cd formal && lake build` passed all 86 jobs. Individual
`lake env leanchecker` runs passed for Adder.ArrLoop, ArrPlain, Aside,
DoArr, DynamicReturn, Facts, FactsTest, Frame, Gen, GenArr, Prelude and
Read. A `collectAxioms` scan over 11,168 imported Adder theorems found
only `propext` and `Quot.sound`. A whole-word scan of `formal/` found
zero forbidden tokens. The diff against `55f6ba9` is empty for all four
trusted files, Lang.lean, Plain.lean, Evm.lean and Check.lean.
