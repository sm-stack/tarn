# Frontend f-5 — typed contracts and verified implementations

Sum and Merkle verification produce the same exported graphs and runtime bytes as f-4.
The shared-frame square example saves 58 execution gas per call. All three changes
use the existing proof boundary. One kernel still has one success width.

## From explicit calls to typed folds

The f-4 handlers use `open Adder.Prelude` and pass calldata through each helper.

```lean
def sum (cd : Call) (xs : ArraySlice) : Word :=
  xs.foldl cd 0 (fun acc x => acc + x)

def hashPair (cd : Call) (a b : Word) : Word :=
  if b < a then keccak cd [b, a] else keccak cd [a, b]

def verify (cd : Call) (proof : ArraySlice) (root leaf : Word) : Word :=
  proof.foldl cd leaf (hashPair cd) == root
```

The f-5 handlers use ordinary Lean operators. Each ABI dispatcher supplies the
instance once. The old explicit API remains available.

```lean
import Adder.Prelude
open Adder
set_option adder.unroll 4
variable [CallCtx]

@[abi "sum(uint256[])(uint256)"]
def sum (xs : CallArray U256) : U256 :=
  xs.foldl 0 (· + ·)

def hashPair (a b : Bytes32) : Bytes32 :=
  if b < a then hashTwo b a else hashTwo a b

@[abi "verify(bytes32[],bytes32,bytes32)(bool)"]
def verify (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root
```

`U256` and `Bytes32` are distinct instantiations of `Word256`. Both carry a
bound below 2²⁵⁶. There is no implicit conversion from `Nat` or between
domains. `Address.ofWord` masks to 160 bits, including on ABI input. `Fp p`
reduces uint256 input modulo a nonzero p and carries a proof of the bound.
Addition and multiplication use ADDMOD and MULMOD. Subtraction adds the
complement modulo p and requires p to fit a word. The author supplies a
prime modulus for field semantics. There is no primality check or field division.
Input masks and reductions cost the same operations as explicit normalization.

The reader derives an equation for the unwrapped fold step and applies
`CallArray.erase` by induction before loop unrolling. The current typed fold
uses the same word domain for elements and accumulator. The three theorems in
[`f5/Equivalence.lean`](../../examples/highlevel/f5/Equivalence.lean) relate
Sum, sorted pair hashing and Boolean verification to the actual f-4 definitions
for arbitrary call contexts, slices and bounded arguments.

## Osaka measurements

Both revisions used the same ABI, workload, 200-run build policy and unroll
factor 4. `examples/highlevel/bench.py` checks graph and hex identity and calls
`evmrun` for every length from 0 through 32. The samples use elements 0 through
n − 1, root 7 and leaf 9. Gas includes dispatch and decoding and excludes
transaction intrinsic gas. All 66 pairs returned identical data with zero gas
delta. The drop at four elements comes from the unrolled loop.

| Handler | Runtime bytes f-4 → f-5 | n = 0 | 1 | 3 | 4 | 16 | 32 | Loop delta |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Sum | 246 → 246 | 335 | 383 | 479 | 428 | 707 | 1079 | 0 |
| Verify | 343 → 343 | 381 | 505 | 747 | 778 | 1960 | 3536 | 0 |

## Registering a fast path

Define both functions first. Put the attribute on the equality theorem so Lean
can resolve both names and check the direction of the equation.

```lean
def target (x y : Nat) := wexp (wadd (mix x) (mix y)) 2

def fastSquare (x y : Nat) :=
  let n := wadd (mix x) (mix y)
  wmul n n

@[impl target fastSquare]
theorem square_eq (x y : Nat) : target x y = fastSquare x y := by
  simp only [target, fastSquare, wexp, wmul, Nat.pow_two]
```

A reachable registration enables the f-1 portfolio on measured builds.
Lean discharges hypotheses from guards and composes the equation with the
reader proofs. The optimizer compares passing candidates in revm.
`adder test` runs its own quick build. `adder profile` traces the selected
runtime. The audit of `f5/fast` proves the original entry directly.

```lean
theorem bytecode (cd : Adder.Call) :
    Adder.Returns cd code [target (cd 4) (cd 36)]
```

| Project | Spec bytes / gas | Selected bytes / gas | Result over two calls |
|---|---:|---:|---|
| fast | 46 / 396 | 44 / 280 | Square by MUL |
| guarded | 25 / 85 | 21 / 74 | Remove MOD after `require! x < 97` |
| missing | 13 / 60 | 13 / 60 | Retain MOD, so 101 returns 4 |

`fast` pins `inline = "never"` for a shared `mix` frame on both sides.
With inlining enabled the optimizer also reached 280 gas from the spec and
chose its smaller 35-byte runtime. The saving depends on code layout.
The profile hint attributes 52.9% of traced gas to `mix` using linked PC
ranges. It needs a named, executed shared frame in a single runtime.
Fully inlined helpers and split bundles get no estimated share.

## Tagged values and typed returns

The reader pushes a single-discriminant match or `casesOn` through transparent
constructor choices. An immediately consumed choice uses the branch itself
as the tag. `TypesTest.lean` checks definitional equality of the entire kernel
against direct branches for both an option and a three-way enum. Static
variant results use a zero-based constructor index followed
by flattened fields with zeroes through the widest payload. This supports
`Option`, finite enums and nonrecursive, unindexed variants with static
payloads. It does not provide a general recursive data representation.
The RLP example matches `Option RlpItem` with byte-slice and list-slice
payloads. It checks short-item framing and literal canonicality. It rejects
long forms and leaves list children uninterpreted.

Standalone typed entries expose a transparent `.asWords` wrapper. ABI projects
expose the generated `.entry` dispatcher. Both encode successful `May T` values
in field order and preserve reverts. The one-word project covers `May U256`,
`May Bool`, addresses, modular arithmetic and `revert! InvalidProof` (09bde339).
The two-word dispatcher returns a pair or a record. The standalone entry
returns `May (Option U256)` with `[1, x + 1]` below five and `[0, 0]` otherwise.

| Project | Runtime bytes | Calls | Total execution gas |
|---|---:|---:|---:|
| typed | 260 | 6 | 1711 |
| pair | 72 | 2 | 257 |
| standalone | 35 | 2 | 132 |
| rlp | 321 | 10 | 4783 |

**f-6 boundary.** [`Compiled.outs`](../../formal/Adder/Kernel.lean#L370-L388)
is a fixed list. On success `outcomeOf` returns `outs.map (nth v.1)` for every
selector. Padding a one-word ABI result to two words would change observable
return data. Mixed widths therefore remain a diagnostic. A single kernel
needs a verified variable-length `RETURN(ptr, len)` path to support them.

## Reproduction

Export `LEAN_NUM_THREADS=2 CHECK_JOBS=1 CARGO_BUILD_JOBS=2` and run
`make check` at the repository root, then `make -C examples/highlevel bench`.
The high-level integration suite runs check, test, build, profile, verify and
audit on the nine [projects](../../examples/highlevel/f5). The audit replays
the selected export, artifact and statement modules with `leanchecker` and
checks the bytecode theorem dependencies against `[propext, Quot.sound]`.
Gas comes from execution measurements. The bytecode theorem proves behavior
and does not certify gas.

The f-5 run passed 32 revm cases and 18 runtime tamper checks. Replay covered
19 changed Lean source modules, 27 generated modules across the nine audits
and the two unselected spec exports for `fast` and `guarded`. Separate
`adder check` runs covered all six SWAR sources, Falcon512 and the Ziren
monolith. The Ziren check used the source and build options without the test
stanza because the held-out proof input was absent.
