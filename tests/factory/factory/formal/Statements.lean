import Factory
import Main
import Factory.Witness
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

theorem layoutLocked : Factory.Book.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified
open Factory.Witness (witness cuts states)

@[irreducible] def code : List Nat := Factory.Witness.code

tx_segments Factory.dispatch code witness cuts states [deploy, deployFailed, deployMade,
  spawn, spawnFailed, spawnMade, collect, collectFailed, collectDone, collectRefused, inspect]

tx_encoded_call Factory.dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
