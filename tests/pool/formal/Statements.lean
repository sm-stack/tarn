import Main
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

set_option Elab.async false
set_option maxRecDepth 16000

-- Two literals. `decide` would compare them character by character.
theorem layoutLocked : Pool.layout = include_str "../storage.lock.json" := rfl

-- The runtime, for any three words after it that the account's code holds.
namespace Verified

-- After each method that calls tokens: what follows its first and its second
-- call, then where the second and the first failed.
tx_segments dispatch code witness cuts states [reserves, sharesOf, setFee,
  swap, swapPaid, swapSent, swapSentFailed, swapPaidFailed,
  seed, seedPaid0, seedPaid1, seedPaid1Failed, seedPaid0Failed,
  mint, mintPaid0, mintPaid1, mintPaid1Failed, mintPaid0Failed,
  burn, burnSent0, burnSent1, burnSent1Failed, burnSent0Failed,
  collect, collectSent0, collectSent1, collectSent1Failed, collectSent0Failed]

tx_encoded_call dispatch code

theorem codeBytes : ∀ b ∈ code, b < 256 := by decide +kernel

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any bytes after it.
namespace Created
tx_deploys create Verified.code code witness cuts

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
