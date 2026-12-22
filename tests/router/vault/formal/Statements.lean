import Main
import Safe.Witness
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

theorem layoutLocked : Safe.Vault.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified
open Safe.Witness (witness cuts states)

@[irreducible] def code : List Nat := Safe.Witness.code

tx_segments Safe.dispatch code witness cuts states [got, deposit, withdraw, withdrawDone, withdrawFailed,
  total, balanceOf, across, acrossDone, acrossFailed, other]

tx_encoded_call Safe.dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
