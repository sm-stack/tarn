/-
STATEMENTS for the kernels with control flow.

What to read: the kernels (`Control/Pick.lean`, `Control/Pow.lean`,
`Control/Rounds.lean`, and `Control/GoldRounds.lean`, whose modulus is
another: `modulo` in `Build.lean` names it), and in the compiler's
`formal/Adder`, `Lang.lean` (what a kernel means) and `Evm.lean` (what the
opcodes do, and what `Returns` says). The checker, its soundness proof and the
generated artifact files need no review: Lean's kernel checks them.

`powPlain_bytecode` and `roundsPlain_bytecode` state ordinary Lean
functions. To read them takes the functions (`Control/Plain.lean`, with the
constants of `Control/Rounds.lean`), what they are written with
(`formal/Adder/Plain.lean`: the arithmetic, `iterate` and `entryAt`; and
`P`, `maskFor` and `Outcome` in `Lang.lean`), and `Evm.lean` with
`Calldata` and `W`: nothing of the kernel language, and no loop of it.
-/
import Adder.Sound
import Control.Pick
import Control.PickArtifact
import Control.Pow
import Control.PowArtifact
import Control.Rounds
import Control.RoundsArtifact
import Control.GoldRounds
import Control.GoldRoundsArtifact
import Control.Plain
import Control.PowPlainArtifact
import Control.RoundsPlainArtifact

open Adder

namespace Control

/-! The modulus of each kernel here is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile pick).modulus = P := rfl
example : (compile pow).modulus = P := rfl
example : (compile rounds).modulus = P := rfl
example : (compile powPlain.kernel).modulus = P := rfl
example : (compile roundsPlain.kernel).modulus = P := rfl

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

/-- The modulus of `goldRounds` is the Goldilocks prime, named with `modulo`. -/
example : (compile goldRounds).modulus = goldilocks := rfl

/-- The bytes compiled from `goldRounds`: its code, then its table of constants. -/
def goldRoundsCode : List Nat := GoldRoundsArtifact.code

/-- On every calldata the code does what `goldRounds` says, modulo the
    Goldilocks prime: it reverts where the number of turns is 9 or more, and
    otherwise returns the state after that many turns, each reading its
    constant from the table. -/
theorem goldRounds_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd goldRoundsCode (outcome goldRounds cd) :=
  GoldRoundsArtifact.runs cd hcd

/-- info: 'Control.goldRounds_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms goldRounds_bytecode

/-- The bytes compiled from `powPlain`: those of `powCode`. -/
def powPlainCode : List Nat := PowPlainArtifact.code

/-- On every calldata, however many turns it asks for, the code returns
    `powPlain` of the two argument words: the function as it is written. -/
theorem powPlain_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Returns cd powPlainCode [powPlain (cd 4) (cd 36)] := by
  have h : Returns cd powPlainCode (denote powPlain.kernel cd) := PowPlainArtifact.returns cd hcd
  rwa [powPlain.denote] at h

/-- info: 'Control.powPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms powPlain_bytecode

/-- The bytes compiled from `roundsPlain`: those of `roundsCode`. -/
def roundsPlainCode : List Nat := RoundsPlainArtifact.code

/-- On every calldata the code does what `roundsPlain` of the two argument
    words is: a revert from 17 turns on, and else the state after them. -/
theorem roundsPlain_bytecode (cd : Calldata) (hcd : ∀ o, cd o < W) :
    Runs cd roundsPlainCode (roundsPlain (cd 4) (cd 36)) := by
  have h : Runs cd roundsPlainCode (outcome roundsPlain.kernel cd) := RoundsPlainArtifact.runs cd hcd
  rwa [roundsPlain.outcome] at h

/-- info: 'Control.roundsPlain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms roundsPlain_bytecode

end Control
