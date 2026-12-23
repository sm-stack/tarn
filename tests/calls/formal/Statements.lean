import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

theorem layoutLocked : Calls.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified

tx_segments dispatch code witness cuts states [got, pay, payDone, payFailed, send,
  borrow, borrowDone, borrowFailed, sum, sumDone, sumFailed,
  around, aroundDone, aroundFailed, setTarget, forwardDone, forwardFailed]

tx_encoded_call dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified
