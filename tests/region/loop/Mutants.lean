/- The entry with a region where its loop is another one. `shared_same` rests on
   `mirror`, which follows the loop of both entries side by side (`Track.turns`)
   and refuses each change here. `make -C tests/region check` runs this file. -/
import Statements

open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
noncomputable section

private def mirrored (t : Track) (b : Flow) : Bool := mirror sharedMatch t {} none [] tidied.body b

example : mirrored sharedTrack shared.body = true := by decide +kernel

/-- `f` done to each loop. -/
private def loops (f : Head → Flow → Flow → Flow) : Flow → Flow
  | .choose i a b => .choose i (loops f a) (loops f b)
  | .branch i a b p => .branch i a b (loops f p)
  | .method p => .method (loops f p)
  | .require i d p => .require i d (loops f p)
  | .arg i j p => .arg i j (loops f p)
  | .read q j p => .read q j (loops f p)
  | .alias y j p => .alias y j (loops f p)
  | .loop h a p => f h a (loops f p)
  | p => p

/-- `f` done to the end of each turn. -/
private def ends (f : List Nat → List Nat → Flow) : Flow → Flow
  | .require i d p => .require i d (ends f p)
  | .read q j p => .read q j (ends f p)
  | .next js ys => f js ys
  | p => p

private def refused (f : Head → Flow → Flow → Flow) : Bool :=
  let b := loops f shared.body
  !decide (b = shared.body) && !mirrored sharedTrack b

theorem rejectCount : refused (fun h a p => .loop {h with count := h.i} a p) = true := by decide +kernel
theorem rejectStart : refused (fun h a p => .loop {h with xs := h.xs.map (· + 1)} a p) = true := by decide +kernel
theorem rejectNoWord : refused (fun h a p => .loop {h with xs := []} a p) = true := by decide +kernel
theorem rejectCarried : refused (fun h a p => .loop {h with js := h.js.map (· + 1)} a p) = true := by decide +kernel
theorem rejectTurn : refused (fun h a p => .loop h (ends (fun js _ => .next js js) a) p) = true := by decide +kernel
theorem rejectShort : refused (fun h a p => .loop h (ends (fun js _ => .next js []) a) p) = true := by decide +kernel
theorem rejectOther : refused (fun h a p => .loop h (ends (fun js ys => .next (js.map (· + 1)) ys) a) p) = true := by
  decide +kernel
theorem rejectStop : refused (fun h a p => .loop h (ends (fun _ _ => .pass) a) p) = true := by decide +kernel
theorem rejectStep : refused (fun h a p => .loop h (match a with | .read _ j b => .read .caller j b | .require _ _ b => b | b => b) p) = true := by
  decide +kernel
theorem rejectNone : refused (fun _ _ p => p) = true := by decide +kernel

/-- What is known in a turn is not known after the loop. -/
private def through : Track → Track
  | .turns t _ => t
  | .fork t u => .fork (through t) (through u)
  | .step t => .step (through t)
  | .see ps t => .see ps (through t)
  | .skip t => .skip (through t)
  | .hold t => .hold (through t)
  | .drop t => .drop (through t)
  | .param x t => .param x (through t)
  | .meet on x y t u v => .meet on x y t u (through v)
  | t => t

theorem rejectTrack : mirrored (through sharedTrack) shared.body = false := by decide +kernel

end
end Verified
