/- Shared code that goes back to another place, that does not start where a
   use of it jumps to, that leaves its caller other words or that the layout
   says other things of. Each change is of one place, and the check of every
   method that runs through it refuses it. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

/-- The methods that call the body of `accrue`. -/
private def users : List Arm := [syncArm,setRateArm,saveArm,takeArm]

private def accepts (l : Layout) (bs : List Nat) (a : Arm) : Bool := check tidied.nodes witness l bs a.1 a.2 none

/-- The first `old` in the whole code replaced: a body can lie before the
    methods that use it. -/
private def refused (a : Arm) (old new : List Nat) : Bool :=
  match patch code 0 old new with
  | some bs => !accepts cuts bs a
  | none => false

theorem original : (users.all (accepts cuts code) && accepts cuts code splitArm) = true := by decide +kernel
-- Bytes that are not in the code are no case.
example : refused syncArm [0xfe,0xfe,0xfe] [0xfe,0xfe,0xff] = false := by decide +kernel

/-! ### Where the body goes back to -/

/-- PUSH2 back, PUSH1 body, JUMP of `sync`. -/
private def call (hi lo : Nat) := [0x61,hi,lo,0x60,0xfc,0x56]

/-- To where another method goes on, and past the JUMPDEST. -/
theorem rejectReturn : (refused syncArm (call 0x02 0xe5) (call 0x02 0xbd) && refused syncArm (call 0x02 0xe5) (call 0x02 0xe6)) = true := by
  decide +kernel
/-- Another method, whose bytes are as they were, still holds. -/
theorem others : (match patch code 0 (call 0x02 0xe5) (call 0x02 0xbd) with
    | some bs => accepts cuts bs setRateArm && accepts cuts bs takeArm
    | none => false) = true := by decide +kernel

/-! ### JUMPDEST -/

/-- The body starts with a byte that is none, and so does what follows the call. -/
theorem rejectEntry : (users.all fun a => refused a [0x5b,0x42,0x60,0x01,0x54] [0x58,0x42,0x60,0x01,0x54]) = true := by
  decide +kernel
theorem rejectBack : refused syncArm (call 0x02 0xe5 ++ [0x5b]) (call 0x02 0xe5 ++ [0x58]) = true := by decide +kernel
/-- The call jumps to another body. -/
theorem rejectBody : refused syncArm (call 0x02 0xe5) [0x61,0x02,0xe5,0x60,0xa1,0x56] = true := by decide +kernel

/-! ### The words that the body leaves -/

/-- SWAP1, SWAP2, SWAP3, JUMP at the end: two words change places, or the
    body jumps to a word that it computed. -/
theorem rejectWords : (users.all fun a => refused a [0x90,0x91,0x92,0x56] [0x90,0x92,0x91,0x56]) = true := by decide +kernel
theorem rejectJump : (users.all fun a => refused a [0x90,0x91,0x92,0x56] [0x90,0x91,0x5b,0x56]) = true := by decide +kernel
/-- The SWAP2 after the first SSTORE reads as if no return address lay
    between. -/
theorem rejectDepth : (users.all fun a => refused a [0x81,0x5f,0x55,0x91,0x60,0x01] [0x81,0x5f,0x55,0x90,0x60,0x01]) = true := by
  decide +kernel

/-! ### What the layout says -/

private def put (pc n : Nat) : Layout := {cuts with sites := cuts.sites.put (pc+1) pc n}

/-- No JUMP is one of shared code. -/
theorem rejectNoSites : (users.all fun a => !accepts {cuts with sites := .nil} code a) = true := by decide +kernel
/-- The return address is said to lie one word off at the entry of the body
    and at the JUMPI in it. -/
theorem rejectSite : (users.all fun a => (cuts.sites.get 0xfc == some 0) && accepts (put 0xfc 0) code a &&
    !accepts (put 0xfc 1) code a) = true := by decide +kernel
/-- The words of one use are not those of another: `sync` with the spans that
    are there for `setRate`. -/
theorem rejectOtherUse : (refused setRateArm (call 0x02 0xbd) (call 0x02 0xe5) && refused syncArm (call 0x02 0xe5) (call 0x02 0x6c)) = true := by
  decide +kernel

end Verified
