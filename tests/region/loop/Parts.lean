/- The same witness, checked as that of a large entry is: in parts of about five
   steps. The entry with the region is then followed up to a cut, on both ways
   of a `choose`, in the arms of a `branch` and after them, and in a turn of the
   loop and after the last. It is then checked once more a step at a time. The
   last command says that each kind of part was there, and has the kernel refuse
   another state at each cut.
   `make -C tests/region check` runs this file. -/
import Main
import Witness
import Tarn.Tx.Segments

open Lean Elab Command Tarn.Tx

-- A declaration that the kernel refuses is an error where it is made.
set_option Elab.async false

namespace Parted

set_option tarn.parts 5 in
tx_segments dispatch Verified.code Verified.witness Verified.cuts Verified.states

/-- info: 'Parted.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Parted.bytecode

example : ∀ (cd : TxCall) (pre : Own), Tarn.EVM.Runs cd pre Verified.code (dispatch cd pre) := bytecode

end Parted

-- One step at a time a way has the most cuts. A statement that had all before it
-- written out would be past any memory here.
namespace Single
set_option tarn.parts 1 in
tx_segments dispatch Verified.code Verified.witness Verified.cuts Verified.states
end Single

/-- What is known at a cut, but for one word that a later step can change. -/
def Changed.later (st : DAG.Twin) : DAG.Twin := {st with top := st.top+1}
def Changed.other (st : DAG.Twin) : DAG.Twin := {st with tip := st.tip+1}

run_cmd
  let env ← getEnv
  for (n,c) in env.constants.map₂.toList do
    if n.getRoot == `Single && c.isTheorem && c.type.sizeWithoutSharing > 20000 then throwError "{n} is of {c.type.sizeWithoutSharing} terms"
  let mine := env.constants.map₂.toList.filter fun (n,_) => n.getRoot == `Parted
  for part in [``DAG.mirror_past,``DAG.mirror_fork,``DAG.mirror_open,``DAG.mirror_meet,``DAG.mirror_turns] do
    unless mine.any fun (_,c) => c.value? (allowOpaque := true) |>.any (·.getUsedConstants.contains part) do
      throwError "no part of mirror uses {part}"
  let mut cuts : Nat := 0
  for (_,c) in mine do
    let some (type,way,on) := c.type.eq? | continue
    unless way.isAppOf ``DAG.Match.paces || way.isAppOf ``DAG.Match.entered do continue
    cuts := cuts+1
    let holds (on : Expr) : CommandElabM Bool := do
      let claim := mkApp3 (mkConst ``Eq [1]) type way on
      try
        liftCoreM <| addDecl (.thmDecl {name := `held, levelParams := [], type := claim, value := mkApp2 (mkConst ``Eq.refl [1]) type way})
        return true
      catch _ => return false
      finally setEnv env
    unless ← holds on do throwError "{way} does not hold a second time"
    for change in [``Changed.later,``Changed.other] do
      if ← holds (mkApp on.appFn! (mkApp (mkConst change) on.appArg!)) then throwError "{change} of a cut is accepted"
  unless cuts > 5 do throwError "{cuts} cuts"
