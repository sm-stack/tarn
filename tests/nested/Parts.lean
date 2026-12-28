/- The witness of `tests/nested`, checked in parts as that of a large entry is.
   A loop is one step of the method that has it, with all of its turns, so that
   the parts end before the outermost loop and after it. `make check` runs this
   file. -/
import Main
import Witness
import Tarn.Tx.Segments

open Lean Elab Command Tarn.Tx

namespace Parted

set_option tarn.parts 12 in
tx_segments Nested.dispatch Verified.code Verified.witness Verified.cuts Verified.states

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

example : ∀ (cd : TxCall) (pre : Own), Runs cd pre Verified.code (Nested.dispatch cd pre) := bytecode

end Parted

namespace Cut
set_option tarn.parts 6 in
tx_tidied Nested.dispatch.read
end Cut

/-- The way out of the innermost loop of `cut` leads to its next turn. -/
def Changed.code : List Nat :=
  let turn := [0x60,0xa5,0x57,0x60,0xf1,0x56]
  match (List.range Verified.code.length).find? fun n => (Verified.code.drop n).take 6 == turn with
  | some n => Verified.code.set (n+4) 0xea
  | none => Verified.code

run_cmd
  let env ← getEnv
  let using_ (root part : Name) := env.constants.map₂.toList.any fun (n,c) => n.getRoot == root &&
    (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains part)
  for (root,part) in [(`Parted,``DAG.walked_ok),(`Parted,``DAG.forked_ok),(`Cut,``DAG.follows_cut),(`Cut,``DAG.follows_turns)] do
    unless using_ root part do throwError "no part of {root} uses {part}"
  let refused (code : Name) : CommandElabM Bool := do
    let kept := (← get).messages
    modify ({· with messages := {}})
    withNamespace `Again do
      elabCommand (← `(set_option tarn.parts 12 in
        tx_segments $(mkIdent `Nested.dispatch) $(mkIdent code) $(mkIdent `Verified.witness) $(mkIdent `Verified.cuts) $(mkIdent `Verified.states)))
    let failed := (← get).messages.hasErrors
    setEnv env
    modify ({· with messages := kept})
    return failed
  if ← refused `Verified.code then throwError "the code fails in parts a second time"
  unless ← refused `Changed.code do throwError "a changed code passes in parts"
