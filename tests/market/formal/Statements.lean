import Main
import Witness
import Tarn.Tx.Segments

open Tarn.Tx

namespace Verified

tx_segments dispatch code witness cuts states

tx_encoded_call dispatch code

/-- info: 'Verified.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.bytecode

/-- info: 'Verified.encodedCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.encodedCall

open SolidityABI in
/-- What Solidity sends for a struct is what `encodedCall` says of the table,
    which has the struct's members one after another. -/
theorem supplyCall (params : List AbiValue) (assets who data : AbiValue) (five : params.length = 5) :
    let supply := dispatch.methods[1]'(by decide)
    encodeCall 0x36994049 [.tuple [.address,.address,.address,.address,.uint256],.uint256,.address,.bytes]
        [.seq params,assets,who,data] =
      encodeCall supply.selector (supply.params.map (·.toAbiType)) (params ++ [assets,who,data]) :=
  encodeCall_flat (ps := []) (us := []) (by simp) (by decide) rfl five

/-- info: 'Verified.supplyCall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Verified.supplyCall
end Verified
