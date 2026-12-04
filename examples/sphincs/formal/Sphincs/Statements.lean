/-
STATEMENTS for two pieces of the leanSPHINCS verifier.

What to read. Each theorem states an ordinary Lean function: the function
(`Sphincs/Pieces.lean`), what it is written with (the arithmetic on words,
`iterate`, `choose` and `keccakOf` in `formal/Adder/Plain.lean`; `Call`,
`Chain` and, for which bytes a hash takes, `cutBytes` in `Lang.lean`), and
`Evm.lean` with `W`. Nothing of the kernel language. The
checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

The hash. Each theorem is about every call, and a call carries the chain
it runs on, whose hash nothing is assumed of: so each holds for every hash
function. The EVM's is Keccak-256.

What these do not say. That `climb` and `chain` are the scheme's: nothing
here names EthLib's specification, and what says the functions compute
what the verifier's statements compute is the run against them, `chain`
on prefix words whose last byte is 1, as a chain's at step 0 is. A path is
read from calldata as the EVM reads it, with nothing checked of the call.
The model has no gas.
-/
import Adder.Sound
import Sphincs.Pieces
import Sphincs.ClimbArtifact
import Sphincs.Climb8Artifact
import Sphincs.ChainArtifact
import Sphincs.Chain3Artifact

open Adder

namespace Sphincs

/-! The modulus of each kernel here is `P`, the one a kernel has when it
    names none (`Compiled` in `Lang.lean`); none of them reduces by it. -/

example : (compile climb.kernel).modulus = P := rfl
example : (compile climb8.kernel).modulus = P := rfl
example : (compile chain.kernel).modulus = P := rfl
example : (compile chain3.kernel).modulus = P := rfl

/-- The bytes compiled from the function `climb`. -/
def climbCode : List Nat := ClimbArtifact.code

/-- On every call the code returns `climb` of the call and its six argument
    words, for every height. -/
theorem climb_bytecode (cd : Call) :
    Returns cd climbCode [climb cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)] := by
  have h : Returns cd climbCode (denote climb.kernel cd) := ClimbArtifact.returns cd
  rwa [climb.denote] at h

/-- info: 'Sphincs.climb_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms climb_bytecode

/-- The bytes compiled from the function `climb8`. -/
def climb8Code : List Nat := Climb8Artifact.code

/-- On every call the code returns `climb8` of the call and its five
    argument words. -/
theorem climb8_bytecode (cd : Call) :
    Returns cd climb8Code [climb8 cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132)] := by
  have h : Returns cd climb8Code (denote climb8.kernel cd) := Climb8Artifact.returns cd
  rwa [climb8.denote] at h

/-- info: 'Sphincs.climb8_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms climb8_bytecode

/-- The bytes compiled from the function `chain`. -/
def chainCode : List Nat := ChainArtifact.code

/-- On every call the code returns `chain` of the call and its three
    argument words. -/
theorem chain_bytecode (cd : Call) :
    Returns cd chainCode [chain cd (cd 4) (cd 36) (cd 68)] := by
  have h : Returns cd chainCode (denote chain.kernel cd) := ChainArtifact.returns cd
  rwa [chain.denote] at h

/-- info: 'Sphincs.chain_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chain_bytecode

/-- The bytes compiled from the function `chain3`. -/
def chain3Code : List Nat := Chain3Artifact.code

/-- On every call the code returns `chain3` of the call and its two
    argument words. -/
theorem chain3_bytecode (cd : Call) :
    Returns cd chain3Code [chain3 cd (cd 4) (cd 36)] := by
  have h : Returns cd chain3Code (denote chain3.kernel cd) := Chain3Artifact.returns cd
  rwa [chain3.denote] at h

/-- info: 'Sphincs.chain3_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chain3_bytecode

end Sphincs
