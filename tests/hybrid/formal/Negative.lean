/- A runtime whose search goes another way than the table says, and tables that
   cannot be searched by halves. Each change of the runtime names the bytes it
   expects and is refused where the original passes. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option Elab.async false
set_option maxRecDepth 16000

namespace Verified

/-- The check of the table: every comparison, with each method taken to hold. -/
private def searches (e : Entry) (bs : List Nat) : Bool :=
  checkWith (some arms) e.nodes witness cuts bs e.body (cut 0 []) none

private def refused (old new : List Nat) : Bool :=
  match patch code 0 old old,patch code 0 old new with
  | some same,some bs => same == code && !searches tidied bs
  | _,_ => false

example : searches tidied code = true := by decide +kernel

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
theorem rejectMethodTarget : refused [0x81,0x10,0x61,0x02,0xd3,0x57] [0x81,0x10,0x61,0x01,0x91,0x57] = true := by
  decide +kernel
theorem rejectOtherHalf : refused [0x81,0x10,0x61,0x02,0xd3,0x57] [0x81,0x10,0x61,0x02,0x0f,0x57] = true := by
  decide +kernel
theorem rejectNoJump : refused [0x81,0x10,0x61,0x02,0xd3,0x57] [0x81,0x10,0x61,0x02,0xd3,0x50] = true := by
  decide +kernel

/-! ### The search of another table -/

/-- The halves of the first comparison in each other's place. -/
private def turned : Flow → Flow
  | .choose i (.choose j a b) q => .choose i q (.choose j a b)
  | .choose i p q => .choose i p (turned q)
  | .read k j p => .read k j (turned p)
  | .alias y j p => .alias y j (turned p)
  | p => p

theorem rejectTurned : (turned tidied.body != tidied.body && !searches {tidied with body := turned tidied.body} code) = true := by
  decide +kernel

end Verified

/-! ### Tables that `hybrid` refuses -/

/-- error: a hybrid table cannot have a fallback -/
#guard_msgs in
tx_dispatch withFallback [transfer, balanceOf, approve, transferFrom, allowance] hybrid 1 fallback topUp

/--
error: hybrid 2 leaves 3 methods to find by halves, and 3 or fewer are asked for one by one. Leave it out
-/
#guard_msgs in
tx_dispatch tooFew [transfer, balanceOf, approve, transferFrom, allowance] hybrid 2

@[external "approve(address,uint256)(uint256)"]
def approveAgain (_ : Address) (value : U256) : Tx U256 := tarn_do return value

/-- error: approveAgain has the selector of approve -/
#guard_msgs in
tx_dispatch sameSelector [transfer, balanceOf, approve, transferFrom, approveAgain] hybrid 1
