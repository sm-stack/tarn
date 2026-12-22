import Main
import Deployer.Witness
import Deployer.Creation
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

theorem layoutLocked : Made.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified
open Deployer.Witness (witness cuts states)

@[irreducible] def code : List Nat := Deployer.Witness.code

tx_segments dispatch code witness cuts states [operator, setOpen, makeFailed, makeMade]

tx_encoded_call dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- What the constructor deploys before the immutable word. -/
def runtime : List Nat := code ++ Child.code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any bytes after it.
namespace Created
open Deployer.Creation (witness cuts)

@[irreducible] def code : List Nat := Deployer.Creation.code

tx_deploys create Verified.runtime code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
