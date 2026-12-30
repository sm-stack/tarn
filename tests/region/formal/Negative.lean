/- A region in the code, in what the witness says of it and in the entry that
   stands between. A change of one of them is refused where it is: by a caller
   alone, by the region at every depth, or by the entry. -/
import Statements
import Tarn.Tx.Patch

open Tarn Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified
noncomputable section

private def count := program.length

/-- The blocks that `bs` does not hold for, by their place in `program`. -/
private def refused (bs : List Nat) (blocks : List Block := program) : List Nat :=
  (List.range count).filter fun k => !(blocks.drop k).head?.any (blockOk shared.nodes witness cuts bs infos (count-1-k))

private def changed (old new : List Nat) : Option (List Nat) := (patch code 0 old new).map refused

theorem original : refused code = [] := by decide +kernel

/-- Where a call is, by its place in `program`, and the region at four depths. -/
private def calls := [1,4,7,9]
private def region := [11,12,13,14]

theorem places : (program.zipIdx.filterMap fun (b,k) => match b.exit with | .call .. => some k | _ => none) = calls ∧
    (program.zipIdx.filterMap fun (b,k) => match b.exit with | .back => some k | _ => none) = region := by decide +kernel

/-! ### The code -/

/-- PUSH1 of the return address, PUSH1 of the region, JUMP: `sync` goes back to
    another JUMPDEST, or to none. -/
theorem rejectReturn : changed [0x60,0x58,0x60,0xfa,0x56] [0x60,0x5a,0x60,0xfa,0x56] = some [1] ∧
    changed [0x60,0x58,0x60,0xfa,0x56] [0x60,0x59,0x60,0xfa,0x56] = some [1] := by decide +kernel

/-- It goes to another place than the region. -/
theorem rejectTarget : changed [0x60,0x58,0x60,0xfa,0x56] [0x60,0x58,0x60,0x5a,0x56] = some [1] := by decide +kernel

/-- TIMESTAMP, or the slot of the rate: NUMBER, or the slot after it. All
    depths refuse the region, and no caller. -/
theorem rejectBody : changed [0x42] [0x43] = some region ∧ changed [0x5f,0x54] [0x59,0x54] = some region := by decide +kernel

/-! ### The calls -/

private def with_ (k : Nat) (f : Exit → Exit) : List Block := program.zipIdx.map fun (b,i) => if i == k then {b with exit := f b.exit} else b

/-- Neither the check of the block nor that of the entry takes the calls so. -/
private def off (k : Nat) (f : Exit → Exit) : Bool := decide (refused code (with_ k f) = [k]) && !recalls (with_ k f) shared

/-- The arguments of `take`: two words of the caller change places, or the
    parameter of the region has another word. -/
private def swapped (i j : Nat) : Exit → Exit
  | .call f r ps xs => .call f r ps ((xs.set i (nth xs j)).set j (nth xs i))
  | x => x
theorem rejectArgument : (decide (refused code (with_ 7 (swapped 3 4)) = [7]) && off 7 (swapped 1 3)) = true := by decide +kernel

/-- `take` enters the region as at the depth of `save`. -/
private def shallow : Exit → Exit
  | .call f r ps xs => .call (f+1) r ps xs
  | x => x
theorem rejectDepth : refused code (with_ 7 shallow) = [7] := by decide +kernel

/-! ### The entry -/

private def follows_ (t : Track) (b : Flow) : Bool := mirror sharedMatch t {} none [] tidied.body b

/-- The first pair of nodes that is said to be worth the same is another. -/
private def bent : Track → Track
  | .see ((i,j,n)::ps) t => .see ((i,j+1,n)::ps) t
  | t => t
theorem rejectMap : (follows_ sharedTrack shared.body && !follows_ (bent sharedTrack) shared.body) = true := by decide +kernel

/-- A step of the region with another operand, in the program and in the entry
    at every call: it writes to the slot that the value names. -/
private def other (p : Flow) : Flow := match p with
  | .read q j p => .read q j (other p)
  | .alias y j p => .alias y j (other p)
  | .require i d p => .require i d (other p)
  | .branch i a b p => .branch i (other a) (other b) (other p)
  | .choose i a b => .choose i (other a) (other b)
  | .write t _ y p => .write t y y p
  | p => p
private def altered : List Block := program.map fun b => match b.exit with | .back => {b with body := other b.body} | _ => b
private def everywhere : Flow → Flow
  | .choose i p q => .choose i (everywhere p) (everywhere q)
  | .method p => .method (everywhere p)
  | .require i d p => .require i d (everywhere p)
  | .read q j p => if j < 101 then .read q j (everywhere p) else other (.read q j p)
  | .alias y j p => .alias y j (everywhere p)
  | p => p
theorem rejectStep : (decide (refused code altered = region) && !recalls altered shared &&
    !follows_ sharedTrack (everywhere shared.body)) = true := by decide +kernel

/-- What follows a call has a word of the region. Its names end there. -/
private def last (x : Nat) : Flow → Flow
  | .finish _ => .finish [x]
  | .write t a b p => .write t a b (last x p)
  | .read q j p => .read q j (last x p)
  | .require i d p => .require i d (last x p)
  | p => p
private def leaked : List Block := program.zipIdx.map fun (b,k) => if k == 10 then {b with body := last 101 b.body} else b
theorem rejectLeak : (decide (refused code leaked = [10]) && !recalls leaked shared) = true := by decide +kernel

end
end Verified
