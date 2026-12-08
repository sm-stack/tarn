/-
STATEMENTS for MiMCSponge.

What to read: the function and its constants (`Mimc/Sponge.lean`,
`Mimc/Consts.lean`), the arithmetic it is written with
(`formal/Adder/Plain.lean`, and `P` in `Lang.lean`), `List.foldl`, and
`Evm.lean` with `Call` and `W`: nothing of the kernel language. The
checker, its soundness proof and the generated artifact file need no
review: Lean's kernel checks them.

The theorem says the bytes compute the function. Not proved: that the
function is what the contract circomlibjs's generator writes computes
(`baseline/generated`); the example's check runs both on 5,000 inputs
and on the edges of the modulus and of a word. The constants are read
out of that contract's bytes, and that they are the hashes the generator
derives from its seed is checked by nothing here. The function was
written from the generator line by line and is as it was written: no
line of it was changed for gas.

Where the code leaves the baseline: the baseline stops with INVALID on a
call whose selector is not `MiMCSponge(uint256,uint256,uint256)`, and
the code here does not look at the selector.
-/
import Adder.Sound
import Mimc.Sponge
import Mimc.SpongeArtifact

open Adder

namespace Mimc

/-! The modulus of the kernel is `P`, the BN254 scalar field's order:
    the one a kernel has when it names none (`Compiled` in `Lang.lean`). -/

example : (compile mimcSponge.kernel).modulus = P := rfl

/-- The bytes compiled from `mimcSponge`. -/
def spongeCode : List Nat := SpongeArtifact.code

/-- On every call the code returns `mimcSponge` of the three argument
    words. The selector is not examined, and nothing but the three words
    is read. -/
theorem mimcSponge_bytecode (cd : Call) :
    Returns cd spongeCode (mimcSponge (cd 4) (cd 36) (cd 68)) := by
  have h : Returns cd spongeCode (denote mimcSponge.kernel cd) := SpongeArtifact.returns cd
  rwa [mimcSponge.denote] at h

/-- info: 'Mimc.mimcSponge_bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms mimcSponge_bytecode

end Mimc
