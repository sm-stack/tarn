/-
STATEMENTS for the kernels with control flow.

What to read: the kernels (`Control/Pick.lean`, `Control/Pow.lean`), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.
-/
import Adder.Sound
import Control.Pick
import Control.PickArtifact
import Control.Pow
import Control.PowArtifact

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

end Control
