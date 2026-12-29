/- The test of the selector 0 changed: of another word than the selector, with its
   ways in each other's place, or left out. `asked_same` does not take these for
   the source, where the original passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
noncomputable section

private def ordered (b : DAG.Entry) : Bool :=
  orders askedMatch askedTables askedMoves0 Zero.dispatch.read b

example : ordered asked = true := by decide +kernel

/-- Whether node `i` asks if the selector is 0. -/
private def isTest (i : Nat) : Bool := asked.nodes[i]? == some (.op .iszero [askedTables.key'])

private def at_ (f : Flow → Flow) : Flow → Flow
  | .choose i a b => if isTest i then f (.choose i a b) else .choose i (at_ f a) (at_ f b)
  | .branch i a b p => if isTest i then f (.branch i a b p) else .branch i (at_ f a) (at_ f b) p
  | .method p => .method (at_ f p)
  | p => p

private def refused (f : Flow → Flow) : Bool :=
  let b : DAG.Entry := ⟨asked.nodes,at_ f asked.body⟩
  !decide (b.body = asked.body) && !ordered b

theorem rejectTurned : refused (fun | .choose i a b => .choose i b a | p => p) = true := by decide +kernel
theorem rejectDropped : refused (fun | .choose _ _ b => b | p => p) = true := by decide +kernel

/-- The same test of node `x`. -/
private def asking (x : Nat) : DAG.Entry :=
  ⟨asked.nodes.mapIdx fun i n => cond (isTest i) (.op .iszero [x]) n,asked.body⟩

/-- The size of the calldata, which `receive` asks for, the value of the call, and
    the node before the selector. -/
theorem rejectSize : ordered (asking 0) = false := by decide +kernel
theorem rejectValue : ordered (asking 2) = false := by decide +kernel
theorem rejectBefore : ordered (asking (askedTables.key'-1)) = false := by decide +kernel
example : asked.nodes.take 3 = [.size,.op .iszero [0],.value] := by decide +kernel
example : ordered (asking askedTables.key') = true := by decide +kernel

end
end Verified
