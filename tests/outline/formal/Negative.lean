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
private def users : List (Block × Info) := [(syncBlock,syncInfo),(setRateBlock,setRateInfo),(saveBlock,saveInfo),(takeBlock,takeInfo)]

private def accepts (l : Layout) (bs : List Nat) (a : Block × Info) : Bool :=
  blockHolds tidied.nodes witness l bs infos a.1 a.2

/-- The first `old` in the whole code replaced: a body can lie before the
    methods that use it. -/
private def refused (a : Block × Info) (old new : List Nat) : Bool :=
  match patch code 0 old new with
  | some bs => !accepts cuts bs a
  | none => false

theorem original : (users.all (accepts cuts code) && accepts cuts code (splitBlock,splitInfo)) = true := by decide +kernel
-- Bytes that are not in the code are no case.
example : refused (syncBlock,syncInfo) [0xfe,0xfe,0xfe] [0xfe,0xfe,0xff] = false := by decide +kernel

/-! ### Where the body goes back to -/

/-- PUSH2 back, PUSH1 body, JUMP of `sync`. -/
private def call (hi lo : Nat) := [0x61,hi,lo,0x60,0xfe,0x56]

/-- To where another method goes on, and past the JUMPDEST. -/
theorem rejectReturn : (refused (syncBlock,syncInfo) (call 0x02 0xec) (call 0x02 0xc6) && refused (syncBlock,syncInfo) (call 0x02 0xec) (call 0x02 0xed)) = true := by
  decide +kernel
/-- Another method, whose bytes are as they were, still holds. -/
theorem others : (match patch code 0 (call 0x02 0xec) (call 0x02 0xc6) with
    | some bs => accepts cuts bs (setRateBlock,setRateInfo) && accepts cuts bs (takeBlock,takeInfo)
    | none => false) = true := by decide +kernel

/-! ### JUMPDEST -/

/-- The body starts with a byte that is none, and so does what follows the call. -/
theorem rejectEntry : (users.all fun a => refused a [0x5b,0x90,0x60,0xe3,0x57] [0x58,0x90,0x60,0xe3,0x57]) = true := by
  decide +kernel
theorem rejectBack : refused (syncBlock,syncInfo) (call 0x02 0xec ++ [0x5b]) (call 0x02 0xec ++ [0x58]) = true := by decide +kernel
/-- The call jumps to other shared code. -/
theorem rejectBody : refused (syncBlock,syncInfo) (call 0x02 0xec) [0x61,0x02,0xec,0x60,0xcf,0x56] = true := by decide +kernel

/-! ### The words that the body leaves -/

/-- PUSH0, MSTORE, SWAP1, SWAP2, JUMP at the end: two words change places, or
    the body jumps to a word that it computed. -/
theorem rejectWords : (users.all fun a => refused a [0x5f,0x52,0x90,0x91,0x56] [0x5f,0x52,0x5b,0x91,0x56]) = true := by decide +kernel
theorem rejectJump : (users.all fun a => refused a [0x5f,0x52,0x90,0x91,0x56] [0x5f,0x52,0x90,0x5b,0x56]) = true := by decide +kernel
/-- The SWAP3 after the first SSTORE reads as if no return address lay
    between. -/
theorem rejectDepth : (users.all fun a => refused a [0x81,0x5f,0x55,0x92,0x60,0x01] [0x81,0x5f,0x55,0x91,0x60,0x01]) = true := by
  decide +kernel

/-! ### What the layout says -/

private def put (pc n : Nat) : Layout := {cuts with sites := cuts.sites.put (pc+1) pc n}

/-- No JUMP is one of shared code. -/
theorem rejectNoSites : (users.all fun a => !accepts {cuts with sites := .nil} code a) = true := by decide +kernel
/-- The return address is said to lie one word off at the entry of the body
    and at the JUMPI in it. -/
theorem rejectSite : (users.all fun a => (cuts.sites.get 0xfe == some 0) && accepts (put 0xfe 0) code a &&
    !accepts (put 0xfe 1) code a) = true := by decide +kernel
/-- The words of one use are not those of another: `sync` with the spans that
    are there for `setRate`. -/
theorem rejectOtherUse : (refused (setRateBlock,setRateInfo) (call 0x02 0xc6) (call 0x02 0xec) && refused (syncBlock,syncInfo) (call 0x02 0xec) (call 0x02 0x72)) = true := by
  decide +kernel

end Verified
