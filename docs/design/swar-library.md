# Adder.Swar

A single EVM word can hold four 64-bit coefficients, eight 32-bit
coefficients, sixteen 16-bit coefficients or one bit of each of 256
binary-field elements. The library uses ordinary Adder word operations.
`Pack4x64`, `Pack8x32`, `Pack16x16` and `Bin256` abbreviate `Nat`, the type
of `Word` in the Prelude. Packed words go directly into `Array Word`.
The representation needs no conversion code or separate runtime tags.

## Use in a contract

```lean
import Adder.Swar
open Adder.Prelude Adder.Swar

def scaleAndAdd (cd : Call) : May (List Word) := do
  let s := cd 0
  require! s < Falcon
  let mut buf : Array Word := zeros 2
  for i in [0:2] do
    let a := cd (32 + 32 * i)
    let b := cd (96 + 32 * i)
    require! inRange8 Falcon a
    require! inRange8 Falcon b
    buf[i] := addMod8 Falcon (mulScalarMod8 Falcon s a) b
  return [buf[0], buf[1]]
```

This manual entry takes five raw calldata words. Adder zero pads short
reads. Add a length check if the wire format requires all five words.
An ABI entry can use the same helpers on decoded arguments.
[The reader tests](../../formal/Adder/SwarTest.lean) exercise `plain_kernel`,
including a checked array loop and an eight-plane product.

## Layout and API

Lane zero is the least significant lane, so it is last in a big-endian
calldata word. For width `b`, lane `i` is `(x / 2^(b*i)) % 2^b` in natural
number arithmetic. In a proof, open `Adder.Swar` and keep the Prelude's
scoped EVM operators out of scope.

| Operation | Meaning and preconditions |
| --- | --- |
| `pack4 f`, `pack8 f`, `pack16 f` | Specification helpers. Supply `f : Nat → Nat` with each in-bounds digit below the lane radix. |
| `unpack4 x i`, `unpack8 x i`, `unpack16 x i` | Project one specification digit. Indices start at zero. |
| `ones b n`, `broadcast b n v` | One or `v` in every lane. Use fixed `b*n = 256` and `v < 2^b`. |
| `get4 x i`, `set4 x i v` | Runtime access for `i < 4` and `v < 2^64`. |
| `bswap4x64`, `bswap8x32`, `bswap16x16` | Reverse bytes within each lane, preserving lane order. |
| `inRange4 p x`, `inRange8 p x`, `inRange16 p x` | Return a word flag for every lane below `p`. The modulus can be at most half the lane radix. |
| `addMod4 p x y`, `subMod4 p x y` | Reduced inputs, `p ≤ 2^62`. |
| `addMod8 p x y`, `subMod8 p x y` | Reduced inputs, `p ≤ 2^30`. |
| `mulScalar4 s x`, `mulScalar8 s x` | One `MUL` for the entire raw product. Scalar and digits must each be below `2^32` or `2^16`, respectively. |
| `mulScalarMod4 p s x`, `mulScalarMod8 p s x` | Reduced scalar and digits. The limits are `p ≤ 2^32` and `p ≤ 2^16`, respectively. |
| `add16 x y` | Full-width addition modulo `2^16` per lane. |
| `widen x`, `narrow a b` | Zero extend even and odd lanes into two words. Interleave the low 16 bits of each 32-bit lane on return. |
| `addBin x y`, `getNibble x i`, `splatNibble v` | XOR, read digit `i < 64`, repeat a digit `v < 16`. |
| `mulF16Bitslice a b`, `mulF256Bitslice a b` | Multiply 256 pairs of elements using `Slice4` or `Slice8`, respectively. |

### Field presets

| Name | Modulus | Typical operations |
| --- | ---: | --- |
| `BabyBear` | 2013265921 | Four-lane multiply-add |
| `KoalaBear` | 2130706433 | Four-lane multiply-add |
| `M31` | 2147483647 | Four-lane multiply-add |
| `Falcon` | 12289 | Eight-lane multiply-add or tight 16-bit storage |
| `MLKEM` | 3329 | Eight-lane multiply-add or tight 16-bit storage |
| `MLDSA` | 8380417 | Eight-lane range check, addition and subtraction |

ML-DSA exceeds the eight-lane product bound. Widening a tight Falcon or
ML-KEM word gives two inputs suitable for eight-lane arithmetic. The
modular proofs use bounds alone, so they also apply to composite moduli.

## Why the parallel operations work

[Core](../../formal/Adder/Swar/Core.lean) defines a radix expansion and
proves that packing and projecting are inverse on bounded inputs.
Word addition and multiplication distribute across that expansion when
each resulting digit fits. Subtraction requires a lower bound on every
minuend to prevent borrowing. A shared multiplier with one low bit per
lane generates repeated constants. The same mask serves both directions
of a swap. Swaps of 8-, 16- and 32-bit blocks compose to reverse bytes.
The proofs check the finite index permutations for arbitrary word data.

For a lane width of `k+1`, set `G = 2^k`. Range checking first tests
whether any lane already has the guard bit set. When all are clear, adding
`G-p` in every lane cannot carry across a boundary. A resulting guard bit
marks a digit at least `p`. The first test catches malicious high bits
that would otherwise be lost. `InRange4 p x` and `InRange8 p x` are the
corresponding Lean propositions.

[Modular](../../formal/Adder/Swar/Modular.lean) corrects candidates
`0 ≤ t < 2p ≤ G` with the same bias. A shift and a mask collect the
guard bits into lane-wise zeros and ones. Multiplying by `p` and
subtracting conditionally removes one modulus without a branch.
Addition passes `x+y` to this step and subtraction passes `x+p-y`.

For fixed-multiplier Barrett reduction (Shoup multiplication), let
`B = 2^d` for half-width `d`. For each reduced digit `x` and scalar
`s < p ≤ B` the computation is

```text
r = floor(s B / p)
q = floor(x r / B)
t = x s - q p
result = correct(t)
```

The reciprocal `r` is common to every lane. Both `x s` and `x r` fit
below `B²`. The high halves of the latter give all the quotients in
parallel. The two floor operations underestimate by less than two
moduli because `x < B`. The raw product takes one `MUL`. Reduction
adds the reciprocal computation, quotient product, shifts, masks and
correction arithmetic.

### Binary fields

[BinPack](../../formal/Adder/Swar/BinPack.lean) represents a polynomial
by its coefficients from lowest to highest degree. Bit `j` across all
planes is element `j`. A nibble-packed word instead holds 64 adjacent
digits and must be transposed before use as bit planes.

```lean
def binaryProduct (a0 a1 a2 a3 b0 b1 b2 b3 : Word) : Slice4 :=
  mulF16Bitslice ⟨a0,a1,a2,a3⟩ ⟨b0,b1,b2,b3⟩
```

The Horner step multiplies the accumulator by X and adds the next
coefficient times the multiplicand. Overflow at degree four contributes
to coefficients 0 and 1 because X⁴ = X + 1. The AES relation
X⁸ = X⁴ + X³ + X + 1 contributes to coefficients 0, 1, 3 and 4.
For each position, projection takes word XOR and AND to Boolean XOR
and AND. Thus the same polynomial evaluation runs independently on all
256 pairs.

## Proof boundary

The public `*_ok`, `unpack_pack*` and `inRange*_iff` theorems in the
[SWAR modules](../../formal/Adder/Swar) give lane or bit equations,
including `set4_ok` for unmodified lanes and `narrow_widen` for the exact
round trip. `inRange_ok` proves the nonzero test used by `require!`.
`mulAdd4_ok` and `mulAdd8_ok` prove the composed lane equation
`(xᵢ * s + yᵢ) % p`. `mulF16Bitslice_ok` and `mulF256Bitslice_ok` equate
projection of the product at every bit with scalar Boolean polynomial
multiplication. Natural-number inputs representing EVM words must fit
below 2²⁵⁶. Lane theorems take an in-bounds index.

The test module pins the dependencies of public results with
`#guard_msgs` and `#print axioms` and checks the entire SWAR theorem
namespace against the allowlist `[propext, Quot.sound]`. Separate
generated `Runs` proofs establish each runtime against its own Lean
entry for every call. The paired benchmark executions check the complete
wire format empirically. The prime-field loops assume reduced inputs
to isolate arithmetic and array costs. Validate untrusted inputs as in
the first example.

## Reproduce the comparison

See [benchmarks/swar](../../benchmarks/swar) for paired workloads.
Check the lane count, operation and input bounds before comparing gas.
The [BabyBear example](../../examples/highlevel/baby/src/Main.lean)
shows the wire format. Run `adder inspect` in the project to review which
range checks are actually in the entry. A proof about reduced lanes
requires evidence for those bounds on every accepted input.
