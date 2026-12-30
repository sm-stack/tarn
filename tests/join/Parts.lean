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

-- One step at a time a way has the most cuts, and no statement has all before it
-- written out.
namespace Single
set_option tarn.parts 1 in
tx_segments dispatch Verified.code Verified.witness Verified.cuts Verified.states
end Single

/-! ### `follow` in parts

The simpler entry alone, in parts of six steps: up to a cut, both sides of a
`choose`, arms and what follows them, and a turn and what follows the last. -/

namespace Cut

set_option tarn.parts 6 in
tx_tidied dispatch.read

noncomputable section
open DAG

/-- The first cut: three steps of the first method. -/
private def first (n : Nat × Nat) (on : Seen) (q : Flow := tidied.body.onto true) : Bool :=
  tidyMatch.cuts n (fused.body.onto true) (tidy.plan.side true) (tidyMatch.side true fused.body tidy.plan {}) q on

theorem holds : first (3,3) tidyAt0 = true := by decide +kernel

-- A node that is not known there, a word bound later that is said to be, or
-- something that no test on the way has said.
theorem rejectSeen : first (3,3) {tidyAt0 with seen := tidyAt0.seen ||| 2^tidyAt0.top} = false := by decide +kernel
theorem rejectDone : first (3,3) {tidyAt0 with done := tidyAt0.done ||| 2^tidyAt0.top} = false := by decide +kernel
theorem rejectTop : first (3,3) {tidyAt0 with top := tidyAt0.top-1} = false := by decide +kernel
theorem rejectTip : first (3,3) {tidyAt0 with tip := tidyAt0.tip-1} = false := by decide +kernel
theorem rejectYes : first (3,3) {tidyAt0 with yes := 0::tidyAt0.yes} = false := by decide +kernel
theorem rejectNo : first (3,3) {tidyAt0 with no := 0::tidyAt0.no} = false := by decide +kernel
theorem rejectCaps : first (3,3) {tidyAt0 with caps := (0,0)::tidyAt0.caps} = false := by decide +kernel
theorem rejectSame : first (3,3) {tidyAt0 with same := (0,1)::tidyAt0.same} = false := by decide +kernel
-- Another number of steps of either, and the steps of another method.
theorem rejectShort : first (2,3) tidyAt0 = false := by decide +kernel
theorem rejectLong : first (3,2) tidyAt0 = false := by decide +kernel
theorem rejectOther : first (3,3) tidyAt0 ((tidied.body.onto false).onto true) = false := by decide +kernel
-- Less may be said.
theorem less : first (3,3) {tidyAt0 with seen := 0, done := 0} = true := by decide +kernel

/-! A cut between a call and what reads its reply is none, though `follow`
    accepts the whole: what is known at a cut says nothing of the reply. -/

private def g : Nodes := [.num 5,.wvar 1]
private def m : Match := ⟨bare g,bare g,sparse [some 0,some 1],.nil⟩
private def call (p : Flow) : Flow := .closed (.words .ecRecover) [0,0,0,0] 1 p
private def plan : Plan := .step 0 1 false .done .done
private def on : Seen := {seen := 3, done := 3, top := 2, tip := 2}

theorem whole : follow m (.turn [] []) (call (.relay true)) plan {} (call (.relay true)) = true := by decide +kernel
theorem rejectReply : m.cuts (1,1) (call (.relay true)) plan {} (call (.relay true)) on = false := by decide +kernel
theorem deaf : m.cuts (1,1) (call (.finish [1])) plan {} (call (.finish [1])) on = true := by decide +kernel

end
end Cut

/-- The second byte is another. -/
def Changed.code : List Nat := Verified.code.set 1 (Verified.code.getD 1 0 + 1)

run_cmd
  let env ← getEnv
  for (n,c) in env.constants.map₂.toList do
    if n.getRoot == `Single && c.isTheorem && c.type.sizeWithoutSharing > 20000 then throwError "{n} is of {c.type.sizeWithoutSharing} terms"
  let mine := env.constants.map₂.toList.filter fun (n,_) => n.getRoot == `Parted
  let using_ (mine : List (Name × ConstantInfo)) (lemma_ : Name) := mine.any fun (_,c) => c.value? (allowOpaque := true) |>.any (·.getUsedConstants.contains lemma_)
  for part in [``DAG.walked_ok,``DAG.forked_ok,``DAG.meets_ok,``DAG.follows_of,``DAG.follows_fork,``DAG.fused_with,``DAG.fits_of,``DAG.at_code] do
    unless using_ mine part do throwError "no check in parts uses {part}"
  let cut := env.constants.map₂.toList.filter fun (n,_) => n.getRoot == `Cut
  for part in [``DAG.follows_cut,``DAG.follows_fork,``DAG.follows_meet,``DAG.follows_turns] do
    unless using_ cut part do throwError "no part of follow uses {part}"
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
