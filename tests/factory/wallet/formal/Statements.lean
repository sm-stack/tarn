import Wallet
import Main
import Wallet.Witness
import Wallet.Creation
import Tarn.Tx.Segments

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

theorem layoutLocked : Wallet.Book.layout = include_str "../storage.lock.json" := by decide +kernel

namespace Verified
open Wallet.Witness (witness cuts states)

@[irreducible] def code : List Nat := Wallet.Witness.code

tx_segments Wallet.dispatch code witness cuts states [got, owner, pay, payDone, payFailed, close]

tx_encoded_call Wallet.dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any bytes after it.
namespace Created
open Wallet.Creation (witness cuts)

@[irreducible] def code : List Nat := Wallet.Creation.code

tx_deploys Wallet.create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
