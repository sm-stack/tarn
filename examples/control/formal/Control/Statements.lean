/-
STATEMENTS for the kernels with control flow.

What to read: the kernels (`Control/Pick.lean`, `Control/Pow.lean`,
`Control/Rounds.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.
-/
import Adder.Sound
import Control.Pick
import Control.PickArtifact
import Control.Pow
import Control.PowArtifact
import Control.Rounds
import Control.RoundsArtifact
import Control.PickRefined
import Control.PowRefined
import Control.RoundsRefined

open Adder

namespace Control

/-- The bytes compiled from `pick`. -/
def pickCode : List Nat := PickArtifact.code

/-- On every calldata the code returns what `pick` denotes, whichever side it takes. -/
theorem pick_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd pickCode (denote pick cd) :=
  PickArtifact.returns cd hcd

/-- info: 'Control.pick_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pick_bytecode

/-- The bytes compiled from `pow`. -/
def powCode : List Nat := PowArtifact.code

/-- On every calldata, however many turns it asks for, the code returns what `pow` denotes. -/
theorem pow_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd powCode (denote pow cd) :=
  PowArtifact.returns cd hcd

/-- `pow(x, n)`: the code returns `x ^ n mod p`, where `x` and `n` are the two
    argument words. It loops `n` times, whatever `n` is. -/
theorem pow_spec (cd : Calldata) (hcd : ∀ o, cd o < W) : Returns cd powCode [cd 4 ^ cd 36 % P] := by
  have h := pow_bytecode cd hcd
  rw [denote_pow] at h
  exact h

/-- info: 'Control.pow_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_spec

/-- The bytes compiled from `rounds`: its code, then its table of constants. -/
def roundsCode : List Nat := RoundsArtifact.code

/-- On every calldata the code does what `rounds` says: it reverts where the
    number of turns is 17 or more, and otherwise returns the state after that
    many turns, each reading its constant from the table. -/
theorem rounds_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd roundsCode (outcome rounds cd) :=
  RoundsArtifact.runs cd hcd

/-- info: 'Control.rounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rounds_bytecode

/-! The same kernels, proved in two layers: the code computes the kernel of
    words it was laid out from, and that kernel computes the source. The bytes
    are the ones above. -/

theorem pick_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd PickRefined.code (outcome pick cd) :=
  PickRefined.runs cd hcd

/-- info: 'Control.pick_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pick_refined

/-- The loop is a loop in the kernel of words too, with its state as words;
    one check of its body covers every number of turns. -/
theorem pow_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd PowRefined.code (outcome pow cd) :=
  PowRefined.runs cd hcd

/-- info: 'Control.pow_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pow_refined

theorem rounds_refined (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd RoundsRefined.code (outcome rounds cd) :=
  RoundsRefined.runs cd hcd

/-- info: 'Control.rounds_refined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rounds_refined

end Control
