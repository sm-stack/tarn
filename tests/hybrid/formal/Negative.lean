/- A runtime whose search goes another way than the table says, and an entry
   that asks for other methods than the source or sends a call elsewhere. Each
   change of the runtime names the bytes it expects, and each change is refused
   where the original passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified
noncomputable section

/-- The check of the table: every comparison, with each method taken to hold. -/
private def searches (ps : List Block) (bs : List Nat) : Bool :=
  (List.range ps.length).all fun k => match ps[k]? with
    | some b => !(b.exit matches .branch ..) || blockOk tidied.nodes witness cuts bs infos (ps.length-1-k) b
    | none => false

private def refused (old new : List Nat) : Bool :=
  match patch code 0 old old,patch code 0 old new with
  | some same,some bs => same == code && !searches program bs
  | _,_ => false

example : searches program code = true := by decide +kernel

/-! ### The pivot

The first is one past the selector of `mint`, 0x40c10f19. One less sends
`mint` to the half that does not have it. One more changes no call that a
method takes, and is another program all the same. -/

theorem rejectPivotBelow : refused [0x63,0x40,0xc1,0x0f,0x1a,0x81,0x10] [0x63,0x40,0xc1,0x0f,0x19,0x81,0x10] = true := by
  decide +kernel
theorem rejectPivotAbove : refused [0x63,0x40,0xc1,0x0f,0x1a,0x81,0x10] [0x63,0x40,0xc1,0x0f,0x1b,0x81,0x10] = true := by
  decide +kernel
-- One further down, in the low half and in the high one.
theorem rejectLowPivot : refused [0x63,0x17,0xdc,0x92,0xf6,0x81,0x10] [0x63,0x17,0xdc,0x92,0xf5,0x81,0x10] = true := by
  decide +kernel
theorem rejectHighPivot : refused [0x63,0x69,0xfe,0x0e,0x2e,0x81,0x10] [0x63,0x69,0xfe,0x0e,0x2d,0x81,0x10] = true := by
  decide +kernel

/-! ### The comparison -/

-- LT as GT, and as EQ.
theorem rejectGreater : refused [0x0f,0x1a,0x81,0x10,0x61] [0x0f,0x1a,0x81,0x11,0x61] = true := by decide +kernel
theorem rejectEqual : refused [0x0f,0x1a,0x81,0x10,0x61] [0x0f,0x1a,0x81,0x14,0x61] = true := by decide +kernel
-- The pivot against itself, and not the selector.
theorem rejectOperand : refused [0x0f,0x1a,0x81,0x10,0x61] [0x0f,0x1a,0x80,0x10,0x61] = true := by decide +kernel

/-! ### Where it goes -/

-- To the start of a method, to a place inside the high half and past the test.
theorem rejectMethodTarget : refused [0x81,0x10,0x61,0x02,0xdb,0x57] [0x81,0x10,0x61,0x01,0x77,0x57] = true := by
  decide +kernel
theorem rejectOtherHalf : refused [0x81,0x10,0x61,0x02,0xdb,0x57] [0x81,0x10,0x61,0x02,0x10,0x57] = true := by
  decide +kernel
theorem rejectNoJump : refused [0x81,0x10,0x61,0x02,0xdb,0x57] [0x81,0x10,0x61,0x02,0xdb,0x50] = true := by
  decide +kernel

/-! ### The search of another table -/

/-- The halves of the first comparison in each other's place. -/
private def halvesTurned : List Block → List Block
  | ⟨p,.branch i a b⟩::bs => ⟨p,.branch i b a⟩::bs
  | bs => bs

theorem rejectTurned : (follows program opened && !follows (halvesTurned program) opened && !searches (halvesTurned program) code) = true := by
  decide +kernel

/-! ### The order

`asked` is the entry in the order of the build, and `asked_same` takes it for
that of the source. What it asks is asked here of an entry that is not. -/

private def ordered (b : DAG.Entry) : Bool :=
  orders askedMatch askedTables (askedMoves0 ++ askedMoves1 ++ askedMoves2) dispatch.read b

example : ordered asked = true := by decide +kernel

/-- `asked` with other numbers. -/
private def refusedNumbers (f : Nat → Nat) : Bool :=
  let b : DAG.Entry := ⟨renumbered f asked.nodes,asked.body⟩
  !decide (b.nodes = asked.nodes) && !ordered b

/-- `asked` with something else from the `n`th test on. The first is that of
    `receive` and the second that of `transfer`. -/
private def refusedFrom (n : Nat) (f : Flow → Flow) : Bool :=
  let b : DAG.Entry := ⟨asked.nodes,atTest f n asked.body⟩
  !decide (b.body = asked.body) && !ordered b

-- `transfer` under the selector of `balanceOf` and the other way round, and one
-- that no method of the source has.
theorem rejectSelectorsSwapped : refusedNumbers (fun
    | 0xa9059cbb => 0x70a08231 | 0x70a08231 => 0xa9059cbb | v => v) = true := by decide +kernel
theorem rejectSelector : refusedNumbers (fun | 0xa9059cbb => 0xa9059cba | v => v) = true := by decide +kernel
-- `mint`, 0x40c10f19, goes to the half that does not have it.
theorem rejectPivot : refusedNumbers (fun | 0x40c10f1a => 0x40c10f19 | v => v) = true := by decide +kernel
-- One more sends every method where it is, and is an order of the same methods.
example : ordered ⟨renumbered (fun | 0x40c10f1a => 0x40c10f1b | v => v) asked.nodes,asked.body⟩ = true := by
  decide +kernel

-- `balanceOf` left out, asked for twice, and with the arm of `transferFrom`.
theorem rejectDropped : refusedFrom 2 (fun | .choose _ _ p => p | p => p) = true := by decide +kernel
theorem rejectTwice : refusedFrom 2 (fun | .choose i a p => .choose i a (.choose i a p) | p => p) = true := by
  decide +kernel
theorem rejectArms : refusedFrom 2 (fun
    | .choose i a (.choose j b p) => .choose i b (.choose j a p) | p => p) = true := by decide +kernel
-- The halves of the first fork in each other's place.
theorem rejectHalves : refusedFrom 5 (fun | .choose i a b => .choose i b a | p => p) = true := by decide +kernel

/-! ### The fallback -/

-- A revert in place of `handle`, after every leaf and after one.
theorem rejectNoFallback : refusedFrom 1 (fun | .branch i a b _ => .branch i a b Asking.fails | p => p) = true := by
  decide +kernel
theorem rejectMissReverts : refusedFrom 10 (fun | .pass => Asking.fails | p => p) = true := by decide +kernel
-- An unknown selector is `balanceOf`.
theorem rejectMissIsMethod : refusedFrom 10 (fun p => match p,asked.body with
    | .pass,.choose _ _ (.branch _ _ (.choose _ a _) _) => a
    | p,_ => p) = true := by decide +kernel

end
end Verified
