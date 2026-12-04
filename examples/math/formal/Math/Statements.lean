/-
STATEMENTS for the word arithmetic examples.

What to read: the kernels (`Math/MulDiv.lean`, `Math/Words.lean`,
`Math/Log2.lean`, `Math/Ints.lean`, `Math/Checked.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means), `Build.lean` (`outcome`,
what a call of one does) and `Evm.lean` (what the opcodes do, and what `Runs`
says). The checker, its soundness proof and the generated artifact file need
no review: Lean's kernel checks them.

`mulDivPlain_bytecode` is about a kernel read from an ordinary Lean
function, and states the function itself. To read it takes that function
(`Math/MulDivPlain.lean`), the arithmetic it is written with
(`formal/Adder/Plain.lean`), and `Evm.lean` for the opcodes and `Runs`,
with `Call`, `W` and `Outcome` from `Lang.lean`. It takes nothing else
of `Lang.lean`, and nothing of `Build.lean`: no node, no `eval`, no
`outcome`.

`gf128_bytecode` and `gf128Bits_bytecode` state two more ordinary
functions (`Math/Gf128.lean`), read the same way: each is a function of
words. Neither says its function is the product of the binary field of
2^128 elements its comment describes, nor that the two are one function:
that is checked only by running them on leanVM's vectors, beside a
Solidity that follows the definition, and one beside the other.

Each theorem says the bytes compute the kernel. That `mulDiv` is `a * b / d`
rounded down, or that a kernel of `words` is the function its comment names,
is not proved here.
-/
import Adder.Sound
import Math.MulDiv
import Math.MulDivArtifact
import Math.Words
import Math.WordsArtifact
import Math.Log2
import Math.Log2Artifact
import Math.Ints
import Math.IntsArtifact
import Math.Checked
import Math.CheckedArtifact
import Math.MulDivPlain
import Math.MulDivPlainArtifact
import Math.Gf128
import Math.Gf128Artifact
import Math.Gf128BitsArtifact

open Adder

namespace Math

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). These
    kernels compute on words alone: none of them reduces by it. -/

example : (compile mulDiv).modulus = P := rfl
example : (compile words).modulus = P := rfl
example : (compile log2).modulus = P := rfl
example : (compile ints).modulus = P := rfl
example : (compile checked).modulus = P := rfl
example : (compile mulDivPlain.kernel).modulus = P := rfl
example : (compile gf128Mul.kernel).modulus = P := rfl
example : (compile gf128MulBits.kernel).modulus = P := rfl

/-- The bytes compiled from `mulDiv`. -/
def mulDivCode : List Nat := MulDivArtifact.code

/-- On every calldata the code does what `mulDiv` says: it reverts with no
    data where the high word of the product is not below the divisor, and
    otherwise returns the word the kernel computes, by one division or by the
    long way. -/
theorem mulDiv_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd mulDivCode (outcome mulDiv cd) :=
  MulDivArtifact.runs cd hcd

/-- info: 'Math.mulDiv_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mulDiv_bytecode

/-- The bytes compiled from `words`. -/
def wordsCode : List Nat := WordsArtifact.code

/-- On every calldata the code returns the seven words `words` denotes. -/
theorem words_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd wordsCode (denote words cd) :=
  WordsArtifact.returns cd hcd

/-- info: 'Math.words_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms words_bytecode

/-- The bytes compiled from `log2`. -/
def log2Code : List Nat := Log2Artifact.code

/-- On every calldata the code returns the word `log2` denotes. -/
theorem log2_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd log2Code (denote log2 cd) :=
  Log2Artifact.returns cd hcd

/-- info: 'Math.log2_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms log2_bytecode

/-- The bytes compiled from `ints`. -/
def intsCode : List Nat := IntsArtifact.code

/-- On every calldata the code returns the seven words `ints` denotes. What
    the signed operations are is `sdivW`, `smodW`, `sltW` and `sarW` in
    `Lang.lean`, which `Evm.lean` takes as the instructions' meaning too. -/
theorem ints_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd intsCode (denote ints cd) :=
  IntsArtifact.returns cd hcd

/-- info: 'Math.ints_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ints_bytecode

/-- The bytes compiled from `checked`. -/
def checkedCode : List Nat := CheckedArtifact.code

/-- On every calldata the code does what `checked` says: it reverts with the
    36 bytes of `Panic(0x11)` where the product or the sum does not fit, with
    those of `Panic(0x12)` where the divisor is zero, the first of these in
    that order, and otherwise returns the quotient. -/
theorem checked_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd checkedCode (outcome checked cd) :=
  CheckedArtifact.runs cd hcd

/-- info: 'Math.checked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked_bytecode

/-- The bytes compiled from `mulDivPlain`, a function of three numbers. -/
def mulDivPlainCode : List Nat := MulDivPlainArtifact.code

/-- On every calldata the code does what `mulDivPlain` of the three argument
    words is: the function as it is written, with no kernel between. -/
theorem mulDivPlain_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Runs cd mulDivPlainCode (mulDivPlain (cd 4) (cd 36) (cd 68)) := by
  have h : Runs cd mulDivPlainCode (outcome mulDivPlain.kernel cd) := MulDivPlainArtifact.runs cd hcd
  rwa [mulDivPlain.outcome] at h

/-- info: 'Math.mulDivPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mulDivPlain_bytecode

/-- The bytes compiled from the function `gf128Mul`. -/
def gf128Code : List Nat := Gf128Artifact.code

/-- On every call the code returns the word `gf128Mul` gives for the two
    argument words. -/
theorem gf128_bytecode (cd : Call) (hcd : ∀ o, cd o < W) : Returns cd gf128Code [gf128Mul (cd 4) (cd 36)] := by
  have h : Returns cd gf128Code (denote gf128Mul.kernel cd) := Gf128Artifact.returns cd hcd
  rwa [gf128Mul.denote] at h

/-- info: 'Math.gf128_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gf128_bytecode

/-- The bytes compiled from the function `gf128MulBits`. -/
def gf128BitsCode : List Nat := Gf128BitsArtifact.code

/-- On every call the code returns the word `gf128MulBits` gives for the two
    argument words. -/
theorem gf128Bits_bytecode (cd : Call) (hcd : ∀ o, cd o < W) :
    Returns cd gf128BitsCode [gf128MulBits (cd 4) (cd 36)] := by
  have h : Returns cd gf128BitsCode (denote gf128MulBits.kernel cd) := Gf128BitsArtifact.returns cd hcd
  rwa [gf128MulBits.denote] at h

/-- info: 'Math.gf128Bits_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gf128Bits_bytecode

end Math
