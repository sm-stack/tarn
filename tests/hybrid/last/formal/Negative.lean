/- The last method with its ways in each other's place, and tables that leave it
   out or give it the selector of another. `asked_same` does not take them for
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
  orders askedMatch askedTables askedMoves0 Last.dispatch.read b

example : ordered asked = true := by decide +kernel

/-- `power(uint256,uint256)`, the last method of the source. -/
private def power : Nat := 0xc04f01fc

/-- The table with `f` done to the test of `power` and what it leads to. -/
private def at_ (f : Flow → Flow) : Flow → Flow
  | .choose i a b =>
    if asks i then f (.choose i a b) else .choose i (at_ f a) (at_ f b)
  | .method p => .method (at_ f p)
  | .require i d p => if asks i then f (.require i d p) else .require i d p
  | p => p
where
  asks (i : Nat) : Bool := match asked.nodes[i]? with
    | some (.op .eq [_,x]) => asked.nodes[x]? == some (.num power)
    | _ => false

private def refused (f : Flow → Flow) : Bool :=
  let b : DAG.Entry := ⟨asked.nodes,at_ f asked.body⟩
  !decide (b.body = asked.body) && !ordered b

private def turned : Flow → Flow
  | .method p => .method (turned p)
  | .require i d p => .require i d (turned p)
  | .read q j p => .read q j (turned p)
  | .choose i a b => .choose i b a
  | p => p

theorem rejectTurned : refused (fun
    | .choose i a p => .choose i (turned a) p
    | .require i d p => .require i d (turned p)
    | p => p) = true := by decide +kernel
theorem rejectDropped : refused (fun | .choose _ _ p => p | _ => .revert (.words [])) = true := by decide +kernel

end
end Verified
