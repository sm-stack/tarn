/- What is proved of the generated code. `tarn build` writes Witness.lean and
   Creation.lean, and the kernel checks them here against Main.lean. -/
import Main
-- An editor marks the next two as missing until the first `tarn build`.
import Witness
import Creation
import Tarn.Tx.Segments
import Tarn.Tx.Constructor

open Tarn.Tx

-- The runtime, for the asset and the owner that the account's code ends in.
namespace Verified
tx_segments dispatch code witness cuts states

-- What is proved, for every call and every state of the account: where its code
-- is these bytes and the words of the immutables, it does what `dispatch` of
-- Main.lean says. It compiles only where `bytecode` says so.
example : ∀ (data : List Nat), data.length = 32*2 → ∀ (cd : TxCall) (pre : Own),
    cd.chain.codeAt (cd.self % 2^160) = code ++ data →
    Runs cd pre (code ++ data) (dispatch cd pre) := bytecode

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall
end Verified

-- The constructor, for the runtime above and any arguments after it.
namespace Created
tx_deploys create Verified.code code witness cuts

-- What is proved: the constructor before the runtime and the words `args` does
-- what `create` of Main.lean says, which returns the code to install.
example : ∀ (args : List Nat) (cd : TxCall) (pre : Own),
    Runs cd pre (code ++ (Verified.code ++ args)) (create Verified.code args cd pre) := bytecode

/-- info: 'Created.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Created.bytecode
end Created
