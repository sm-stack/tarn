import Tarn.Tx.Parts
open Tarn Tarn.Tx.DAG

namespace SharedBackEdge

private def code := [0x5b,0x56,0x5b,0x56,0x5b,0]
private def path := layout [(0,⟨1,[]⟩),(2,⟨1,[]⟩),(4,⟨1,[]⟩)] (sites := [(1,0),(3,0)])
private def witness : Witness := ⟨[],[],[],[],[],[]⟩
private def start : Kernel.CState := ⟨0,[.lit 2,.lit 4],[]⟩
private def inner : Kernel.CState := ⟨2,[.lit 4],[]⟩
private def outer : Kernel.CState := ⟨4,[],[]⟩

-- Consume one address at each transfer. Each successor must preserve
-- the rest of the caller's stack exactly.
example : heldHop path witness code 32 start = some inner := by decide +kernel
example : heldHop path witness code 32 start ≠ some outer := by decide +kernel
example : heldHop path witness [0x5b,0x56,0x00,0x56,0x5b,0] 32 start = none := by decide +kernel

theorem throughBoth : path.below witness code 32 3 start = some ⟨5,[],[]⟩ := by
  refine heldHop_ok (u := inner) (by decide +kernel) ?_
  refine heldHop_ok (u := outer) (by decide +kernel) ?_
  decide +kernel

/-- info: 'SharedBackEdge.throughBoth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms throughBoth

end SharedBackEdge
