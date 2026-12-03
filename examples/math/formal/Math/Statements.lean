/-
STATEMENTS for the word arithmetic examples.

What to read: the kernels (`Math/MulDiv.lean`, `Math/Words.lean`,
`Math/Log2.lean`, `Math/Ints.lean`, `Math/Checked.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means), `Build.lean` (`outcome`,
what a call of one does) and `Evm.lean` (what the opcodes do, and what `Runs`
says). The checker, its soundness proof and the generated artifact file need
no review: Lean's kernel checks them.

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
import Math.MulDivRefined
import Math.WordsRefined
import Math.Log2Refined
import Math.IntsRefined
import Math.CheckedRefined

open Adder

namespace Math

/-- The bytes compiled from `mulDiv`. -/
def mulDivCode : List Nat := MulDivArtifact.code

/-- On every calldata the code does what `mulDiv` says: it reverts with no
    data where the high word of the product is not below the divisor, and
    otherwise returns the word the kernel computes, by one division or by the
    long way. -/
theorem mulDiv_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd mulDivCode (outcome mulDiv cd) :=
  MulDivArtifact.runs cd hcd

/-- info: 'Math.mulDiv_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mulDiv_bytecode

/-- The bytes compiled from `words`. -/
def wordsCode : List Nat := WordsArtifact.code

/-- On every calldata the code returns the seven words `words` denotes. -/
theorem words_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd wordsCode (denote words cd) :=
  WordsArtifact.returns cd hcd

/-- info: 'Math.words_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms words_bytecode

/-- The bytes compiled from `log2`. -/
def log2Code : List Nat := Log2Artifact.code

/-- On every calldata the code returns the word `log2` denotes. -/
theorem log2_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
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
theorem ints_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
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
theorem checked_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd checkedCode (outcome checked cd) :=
  CheckedArtifact.runs cd hcd

/-- info: 'Math.checked_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked_bytecode

/-! The same kernels, proved in two layers: the code computes the kernel of
    words it was laid out from, and that kernel computes the source. The bytes
    are the ones above. -/

theorem mulDiv_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd MulDivRefined.code (outcome mulDiv cd) :=
  MulDivRefined.runs cd hcd

/-- info: 'Math.mulDiv_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mulDiv_refined

theorem words_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd WordsRefined.code (outcome words cd) :=
  WordsRefined.runs cd hcd

/-- info: 'Math.words_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms words_refined

theorem log2_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd Log2Refined.code (outcome log2 cd) :=
  Log2Refined.runs cd hcd

/-- info: 'Math.log2_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms log2_refined

theorem ints_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd IntsRefined.code (outcome ints cd) :=
  IntsRefined.runs cd hcd

/-- info: 'Math.ints_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ints_refined

theorem checked_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd CheckedRefined.code (outcome checked cd) :=
  CheckedRefined.runs cd hcd

/-- info: 'Math.checked_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked_refined

end Math
