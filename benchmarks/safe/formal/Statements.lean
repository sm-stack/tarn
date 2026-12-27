/- What is proved of the generated code. `tarn build` writes Witness.lean and
   Creation.lean, and the kernel checks them here against Main.lean. -/
import Main
-- An editor marks the next two as missing until the first `tarn build`.
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

-- Fails if the storage layout is not the one that is locked.
theorem layoutLocked : Safe.S.layout = include_str "../storage.lock.json" := rfl

-- The singleton that every proxy delegates to.
namespace Verified
tx_segments Safe.dispatch code witness cuts states

tx_encoded_call Safe.dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any bytes after it.
namespace Created
tx_deploys Safe.create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
