/-
STATEMENTS for two pieces of the leanSPHINCS verifier, kept as tests: a
tree's climb, as a loop and written out, and three steps of a chain; and
for `leaf4`, four walks of a hash and the hash of their ends, written
here, in the form the optimizer kept and in each of its two forms.
And for `hops`, two such walks of at most five steps, read with `walk`
by cases of its steps: the theorem states `hops` as written, a loop each.
And for `stretch`, two windows of an array, neither from its first entry.

What to read. Each theorem states an ordinary Lean function: the function
(`Hashes/Pieces.lean`), what it is written with (the arithmetic on words,
`iterate`, `choose` and `keccakOf` in `formal/Tarn/Plain.lean`; `Call`,
`Chain` and, for which bytes a hash takes, `cutBytes` in `Lang.lean`), and
`Machine.lean` with `W`. Nothing of the kernel language. The
checker, its soundness proof and the generated artifact files need no
review: Lean's kernel checks them.

The hash. Each theorem is about every call, and a call carries the chain
it runs on, whose hash nothing is assumed of: so each holds for every hash
function. The EVM's is Keccak-256.

What these do not say. That `climb`, `climb8` and `chain3` are the
scheme's: nothing here names EthLib's specification, and what says the
functions compute
what the verifier's statements compute is the run against them, `chain3`
on prefix words whose last byte is 1, as a chain's at step 0 is. A path is
read from calldata as the EVM reads it, with nothing checked of the call.
The model has no gas.

`Machine.lean` reads with `Tx/Tree.lean`. Each `_stock` theorem is what the
checker proves, on the machine of `Evm.lean`: a step of the proof, and
nothing to review.
-/
import Tarn.Proof.Machine
import Hashes.Pieces
import Hashes.ClimbArtifact
import Hashes.Climb8Artifact
import Hashes.Chain3Artifact
import Hashes.Leaf4Artifact
import Hashes.Leaf4CalledArtifact
import Hashes.Leaf4WalkArtifact
import Hashes.HopsArtifact
import Hashes.StretchArtifact

open Tarn
open Tx (TxCall Own)

namespace Hashes

/-! The modulus of each kernel here is `P`, the one a kernel has when it
    names none (`Compiled` in `IR.lean`); none of them reduces by it. -/

example : climb.kernel.modulus = P := rfl
example : climb8.kernel.modulus = P := rfl
example : chain3.kernel.modulus = P := rfl
example : leaf4.kernel.modulus = P := rfl
example : leaf4.placing.walk.kernel.modulus = P := rfl
example : stretch.kernel.modulus = P := rfl

/-- The bytes compiled from the function `climb`. -/
def climbCode : List Nat := ClimbArtifact.code

theorem climb_stock (cd : Call) :
    Returns cd climbCode [climb cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)] :=
  ClimbArtifact.function cd

/-- On every call the code returns `climb` of the call and its six argument
    words, for every height. -/
theorem climb_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own climbCode (EVM.ended own (.returns [climb cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100) (cd.toCall 132) (cd.toCall 164)])) :=
  (EVM.runs_of_stock (by decide +kernel) climb_stock cd own :)

/-- info: 'Hashes.climb_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms climb_bytecode

/-- The bytes compiled from the function `climb8`. -/
def climb8Code : List Nat := Climb8Artifact.code

theorem climb8_stock (cd : Call) :
    Returns cd climb8Code [climb8 cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132)] := by
  have h : Returns cd climb8Code (climb8.kernel.denote cd) := Climb8Artifact.returns cd
  rwa [climb8.denote] at h

/-- On every call the code returns `climb8` of the call and its five
    argument words. -/
theorem climb8_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own climb8Code (EVM.ended own (.returns [climb8 cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100) (cd.toCall 132)])) :=
  (EVM.runs_of_stock (by decide +kernel) climb8_stock cd own :)

/-- info: 'Hashes.climb8_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms climb8_bytecode

/-- The bytes compiled from the function `chain3`. -/
def chain3Code : List Nat := Chain3Artifact.code

theorem chain3_stock (cd : Call) :
    Returns cd chain3Code [chain3 cd (cd 4) (cd 36)] := by
  have h : Returns cd chain3Code (chain3.kernel.denote cd) := Chain3Artifact.returns cd
  rwa [chain3.denote] at h

/-- On every call the code returns `chain3` of the call and its two
    argument words. -/
theorem chain3_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own chain3Code (EVM.ended own (.returns [chain3 cd.toCall (cd.toCall 4) (cd.toCall 36)])) :=
  (EVM.runs_of_stock (by decide +kernel) chain3_stock cd own :)

/-- info: 'Hashes.chain3_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms chain3_bytecode

/-- The bytes compiled from the function `leaf4`: the form the optimizer
    kept, and each of the two forms kept as it is. All three state the
    function as it is written. -/
noncomputable def leaf4Code : List Nat := Leaf4Artifact.code
noncomputable def leaf4CalledCode : List Nat := Leaf4CalledArtifact.code
noncomputable def leaf4WalkCode : List Nat := Leaf4WalkArtifact.code

theorem leaf4_stock (cd : Call) :
    Returns cd leaf4Code [leaf4 cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)] :=
  Leaf4Artifact.function cd

/-- On every call the code returns `leaf4` of the call and its six
    argument words. -/
theorem leaf4_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own leaf4Code (EVM.ended own (.returns [leaf4 cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100) (cd.toCall 132) (cd.toCall 164)])) :=
  (EVM.runs_of_stock (by decide +kernel) leaf4_stock cd own :)

theorem leaf4_called_stock (cd : Call) :
    Returns cd leaf4CalledCode [leaf4 cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)] :=
  Leaf4CalledArtifact.function cd

/-- The same of the code with `walk` called. -/
theorem leaf4_called_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own leaf4CalledCode (EVM.ended own (.returns [leaf4 cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100) (cd.toCall 132) (cd.toCall 164)])) :=
  (EVM.runs_of_stock (by decide +kernel) leaf4_called_stock cd own :)

theorem leaf4_walk_stock (cd : Call) :
    Returns cd leaf4WalkCode [leaf4 cd (cd 4) (cd 36) (cd 68) (cd 100) (cd 132) (cd 164)] :=
  Leaf4WalkArtifact.function cd

/-- The same of the code with `walk` written out where it is called. -/
theorem leaf4_walk_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own leaf4WalkCode (EVM.ended own (.returns [leaf4 cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100) (cd.toCall 132) (cd.toCall 164)])) :=
  (EVM.runs_of_stock (by decide +kernel) leaf4_walk_stock cd own :)

/-- info: 'Hashes.leaf4_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leaf4_bytecode

/-- info: 'Hashes.leaf4_called_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leaf4_called_bytecode

/-- info: 'Hashes.leaf4_walk_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leaf4_walk_bytecode

/-- The bytes compiled from the function `hops`, read with `walk` by cases
    of its steps. -/
noncomputable def hopsCode : List Nat := HopsArtifact.code

theorem hops_stock (cd : Call) :
    Returns cd hopsCode [hops cd (cd 4) (cd 36) (cd 68) (cd 100)] :=
  HopsArtifact.function cd

/-- On every call the code returns `hops` of the call and its four
    argument words: the function as it is written, each walk a loop. -/
theorem hops_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own hopsCode (EVM.ended own (.returns [hops cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68) (cd.toCall 100)])) :=
  (EVM.runs_of_stock (by decide +kernel) hops_stock cd own :)

/-- info: 'Hashes.hops_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hops_bytecode

theorem stretch_stock (cd : Call) :
    Runs cd StretchArtifact.code (.of (stretch cd (cd 4) (cd 36) (cd 68))) :=
  stretch.outcome cd ▸ StretchArtifact.runs cd

/-- On every call the code does what `stretch` (`Hashes/Stretch.lean`) says
    of the call and its three argument words, whatever the first two are. -/
theorem stretch_bytecode (cd : TxCall) (own : Own) :
    EVM.Runs cd own StretchArtifact.code (EVM.ended own (.of (stretch cd.toCall (cd.toCall 4) (cd.toCall 36) (cd.toCall 68)))) :=
  (EVM.runs_of_stock (by decide +kernel) stretch_stock cd own :)

/-- info: 'Hashes.stretch_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stretch_bytecode

end Hashes
