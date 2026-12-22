import Statements
import Fixtures
import Kernels
import Tarn.Tx.Timer

open Tarn.Tx Tarn.Tx.DAG
set_option Elab.async false
set_option maxRecDepth 16000

namespace Share4
#measure_tx share4 in
theorem checked : accepts (entry (sharing 4)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (sharing 4)).run cd pre) :=
  DAG.verified checked cd pre
end Share4

namespace Share8
#measure_tx share8 in
theorem checked : accepts (entry (sharing 8)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (sharing 8)).run cd pre) :=
  DAG.verified checked cd pre
end Share8

namespace Share12
#measure_tx share12 in
theorem checked : accepts (entry (sharing 12)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (sharing 12)).run cd pre) :=
  DAG.verified checked cd pre
end Share12

namespace Share16
#measure_tx share16 in
theorem checked : accepts (entry (sharing 16)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (sharing 16)).run cd pre) :=
  DAG.verified checked cd pre
end Share16

namespace Diamond2
#measure_tx diamond2 in
theorem checked : accepts (entry (diamonds 2)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (diamonds 2)).run cd pre) :=
  DAG.verified checked cd pre
end Diamond2

namespace Diamond4
#measure_tx diamond4 in
theorem checked : accepts (entry (diamonds 4)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (diamonds 4)).run cd pre) :=
  DAG.verified checked cd pre
end Diamond4

namespace Diamond6
#measure_tx diamond6 in
theorem checked : accepts (entry (diamonds 6)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (diamonds 6)).run cd pre) :=
  DAG.verified checked cd pre
end Diamond6

namespace Diamond8
#measure_tx diamond8 in
theorem checked : accepts (entry (diamonds 8)) witness cuts code = true := by decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry (diamonds 8)).run cd pre) :=
  DAG.verified checked cd pre
end Diamond8

namespace Totals

theorem checked : (loopEntry increment totals).accepts witness cuts code back = true := by
  decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code ((loopEntry increment totals).run cd pre) :=
  Loop.verified checked cd pre

def countUp : Nat → Tx (List Nat)
  | 0 => do
    let x ← sload 9
    let n ← Tarn.Core.callWord 0
    return [x,n]
  | n+1 => do
    let x ← sload 9
    sstore 9 (Tarn.wadd x 1)
    countUp n

theorem source (cd : TxCall) (s : Own) (n : Nat) :
    (loopEntry increment totals).iter cd n s = countUp n cd s := by
  induction n generalizing s with
  | zero => rw [Loop.iter,countUp]; unfold Tarn.Core.callWord; rfl
  | succ n ih =>
    rw [Loop.iter,countUp]
    obtain ⟨call,caller,static,self,ctx⟩ := cd
    cases static
    · exact ih (s.sstore 9 (Tarn.wadd (s.slot 9 % Tarn.W) 1))
    · rfl

theorem compiled (cd : TxCall) (s : Own) :
    Runs cd s code (countUp (cd.toCall 0) cd s) := by
  rw [← source]
  exact bytecode cd s
/-- info: 'Totals.compiled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms compiled
end Totals

namespace Notify

theorem checked : accepts (entry notify) witness cuts code = true := by decide +kernel

-- The mask of the address is a power, which unification would unfold.
attribute [local irreducible] notify in
theorem bytecode (cd : TxCall) (pre : Own) : Runs cd pre code ((entry notify).run cd pre) :=
  DAG.verified checked cd pre
end Notify

namespace NameWords

theorem checked : accepts (entry nameWords (some false)) witness cuts code = true := by
  decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code ((entry nameWords (some false)).run cd pre) :=
  DAG.verified checked cd pre
end NameWords

namespace EchoBytes

theorem checked : accepts (entry echoBytes (some true)) witness cuts code = true := by
  decide +kernel

theorem bytecode (cd : TxCall) (pre : Own) :
    Runs cd pre code ((entry echoBytes (some true)).run cd pre) :=
  DAG.verified checked cd pre
end EchoBytes

/-- info: 'Totals.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Totals.bytecode
/-- info: 'Diamond8.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Diamond8.bytecode
/-- info: 'Notify.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Notify.bytecode
/-- info: 'NameWords.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NameWords.bytecode
/-- info: 'EchoBytes.bytecode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EchoBytes.bytecode
