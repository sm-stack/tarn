/- The witness of `tests/outline`, checked in parts as that of a large entry
   is. A part can then start in shared code, where the layout goes by the
   return address. `make check` runs this file. -/
import Main
import Witness
import Tarn.Tx.Segments

namespace Parted

set_option tarn.parts 12 in
tx_segments dispatch Verified.code Verified.witness Verified.cuts Verified.states

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

example : ∀ (cd : Tarn.Tx.TxCall) (pre : Tarn.Tx.Own), Tarn.EVM.Runs cd pre Verified.code (dispatch cd pre) := bytecode

end Parted

/-- The layout without the places of shared code. -/
def Changed.cuts : Tarn.Tx.DAG.Layout :=
  {Verified.cuts with sites := .nil}

open Lean Elab Command in
run_cmd
  let env ← getEnv
  let walked := env.constants.map₂.toList.filter fun (n,c) => n.getRoot == `Parted &&
    (c.value? (allowOpaque := true) |>.any (·.getUsedConstants.contains ``Tarn.Tx.DAG.walked_ok))
  unless walked.length ≥ 5 do throwError "a block is not checked in parts"
  let kept := (← get).messages
  modify ({· with messages := {}})
  withNamespace `Again do
    elabCommand (← `(set_option tarn.parts 12 in
      tx_segments $(mkIdent `dispatch) $(mkIdent `Verified.code) $(mkIdent `Verified.witness) $(mkIdent `Changed.cuts) $(mkIdent `Verified.states)))
  let failed := (← get).messages.hasErrors
  setEnv env
  modify ({· with messages := kept})
  unless failed do throwError "shared code passes in parts without its sites"
