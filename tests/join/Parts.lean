/- The witness of `tests/join`, checked as that of a large entry is: in parts,
   and with no code for what the compiler could not take. The entry is far too
   small for that by itself. `tarn.parts` asks for it, and the last command
   says that each kind of part was there. `make check` runs this file. -/
import Main
import Witness
import Tarn.Tx.Segments

open Lean Elab Command Tarn.Tx

namespace Parted

set_option tarn.parts 12 in
tx_segments dispatch Verified.code Verified.witness Verified.cuts Verified.states

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

example : ∀ (cd : TxCall) (pre : Own), Runs cd pre Verified.code (dispatch cd pre) := bytecode

end Parted

/-- The second byte is another. -/
def Changed.code : List Nat := Verified.code.set 1 (Verified.code.getD 1 0 + 1)

run_cmd
  let env ← getEnv
  let mine := env.constants.map₂.toList.filter fun (n,_) => n.getRoot == `Parted
  let using_ (lemma_ : Name) := mine.any fun (_,c) => c.value? (allowOpaque := true) |>.any (·.getUsedConstants.contains lemma_)
  for part in [``DAG.walked_ok,``DAG.forked_ok,``DAG.meets_ok,``DAG.follow_fork,``DAG.fused_with,``DAG.fits_of,``DAG.at_code] do
    unless using_ part do throwError "no check in parts uses {part}"
  let blocks := mine.filter fun (n,_) => n.isStr && n.getString!.endsWith "Block"
  unless blocks.length > 9 && blocks.all fun (n,_) => isNoncomputable env n do throwError "a block has code"
  -- The same witness holds of its own code alone.
  let refused (code : Name) : CommandElabM Bool := do
    let kept := (← get).messages
    modify ({· with messages := {}})
    withNamespace `Again do
      elabCommand (← `(set_option tarn.parts 12 in
        tx_segments $(mkIdent `dispatch) $(mkIdent code) $(mkIdent `Verified.witness) $(mkIdent `Verified.cuts) $(mkIdent `Verified.states)))
    let failed := (← get).messages.hasErrors
    setEnv env
    modify ({· with messages := kept})
    return failed
  if ← refused `Verified.code then throwError "the code fails in parts a second time"
  unless ← refused `Changed.code do throwError "a changed code passes in parts"
