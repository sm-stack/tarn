/- Joins inside code that several methods use. `authorized` is a region and
   `trusted` a body of `outline.rs`. A JUMP there that goes to another place or
   that lands on no JUMPDEST is refused by the region alone, or by every method
   that runs through the body and by no other. So is a JUMP of the body that is
   taken for one that leaves it, and an arm that leaves another word. -/
import Statements
import Tarn.Tx.Patch

open Tarn Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified
noncomputable section

private def count := program.length

/-- The blocks that do not hold, by their place in `program`. -/
private def refused (l : Layout) (bs : List Nat) : List Nat :=
  (List.range count).filter fun k => !(program.drop k).head?.any (blockOk shared.nodes witness l bs infos (count-1-k))

private def changed (old new : List Nat) : Option (List Nat) := (patch code 0 old new).map (refused cuts)

theorem original : refused cuts code = [] := by decide +kernel

/-- The region of `authorized`, and `scale`, `split` and `rest`, which run
    through the body of `trusted`. `gain`, at 24, has the helper in place: its
    words were laid out in another order. -/
private def region := [25]
private def trusted := [19,21,23]

theorem places : (program.zipIdx.filterMap fun (b,k) => match b.exit with | .call .. => some k | _ => none) = [1,4,7,10,13,16] ∧
    (program.zipIdx.filterMap fun (b,k) => match b.exit with | .back => some k | _ => none) = region := by decide +kernel

/-! ### The JUMP to the join -/

/-- With no word above the return address it is one that leaves the body. -/
theorem rejectHop : cuts.sites.get 0x2e5 = some 3 ∧
    refused {cuts with sites := cuts.sites.put 0x2e6 0x2e5 0} code = trusted := by decide +kernel

/-- PUSH join, JUMP: to where the other arm starts. -/
theorem rejectTarget : changed [0x60,0xbf,0x56] [0x60,0xbc,0x56] = some region ∧
    changed [0x61,0x02,0xed,0x56] [0x61,0x02,0xe6,0x56] = some trusted := by decide +kernel

/-! ### What is there -/

/-- The join starts with a byte that is no JUMPDEST. -/
theorem rejectJoin : changed [0x50,0x50,0x5b,0x56] [0x50,0x50,0x58,0x56] = some region ∧
    changed [0x50,0x50,0x5b,0x90,0x61,0x03,0x1b] [0x50,0x50,0x58,0x90,0x61,0x03,0x1b] = some trusted := by decide +kernel

/-- PUSH1 1, SWAP4: the owner itself is not trusted. -/
theorem rejectWord : changed [0x60,0x01,0x93,0x50,0x50,0x50,0x5b] [0x60,0x00,0x93,0x50,0x50,0x50,0x5b] = some trusted := by decide +kernel

end
end Verified
