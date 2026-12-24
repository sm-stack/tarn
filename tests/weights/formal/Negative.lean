/- Code that two of three methods share, since Tarn.toml gives the third a
   weight. A change of the shared code is refused for the two, and the third,
   which has the same steps in place, still holds. A change of its own copy
   is refused for it alone. -/
import Statements
import Tarn.Tx.Patch

open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

/-- The methods that call the body, which logs what `accrue` did. -/
private def users : List (Block × Info) := [(leaveBlock,leaveInfo),(setRateBlock,setRateInfo)]

private def accepts (l : Layout) (bs : List Nat) (a : Block × Info) : Bool :=
  blockHolds tidied.nodes witness l bs infos a.1 a.2

/-- The code with the first `old` from byte `n` on replaced. The methods in
    `good` still hold then, and none of those in `bad` does. -/
private def splits (n : Nat) (old new : List Nat) (bad good : List (Block × Info)) : Bool :=
  match patch code n old new with
  | some bs => bad.all (fun a => !accepts cuts bs a) && good.all (accepts cuts bs)
  | none => false

theorem original : ((stakeBlock,stakeInfo) :: users).all (accepts cuts code) = true := by decide +kernel
-- Bytes that are not in the code are no case.
example : splits 0 [0xfe,0xfe,0xfe] [0xfe,0xfe,0xff] [] [] = false := by decide +kernel

/-! ### The body, at 0x5a -/

/-- It starts with a byte that is no JUMPDEST. -/
theorem rejectEntry : splits 0x5a [0x5b,0x91,0x90,0x5f,0x52] [0x58,0x91,0x90,0x5f,0x52] users [(stakeBlock,stakeInfo)] = true := by
  decide +kernel
/-- SWAP1 for SWAP2: the return address is no longer below the words. -/
theorem rejectWords : splits 0x5a [0x5b,0x91,0x90,0x5f,0x52] [0x5b,0x90,0x90,0x5f,0x52] users [(stakeBlock,stakeInfo)] = true := by
  decide +kernel
/-- The log has another topic: in the body, and in the copy that `stake` has. -/
theorem rejectTopic : splits 0x5a [0x7f,0xe0,0xc5,0x0b] [0x7f,0xe0,0xc5,0x0c] users [(stakeBlock,stakeInfo)] = true := by decide +kernel
theorem rejectOwnTopic : splits 0x17f [0x7f,0xe0,0xc5,0x0b] [0x7f,0xe0,0xc5,0x0c] [(stakeBlock,stakeInfo)] users = true := by decide +kernel

/-! ### Where a call of the body goes back to -/

/-- `leave` goes on in `setRate`, and `setRate` past its JUMPDEST. -/
theorem rejectReturn : splits 0xfb [0x61,0x01,0x5c,0x60,0x5a,0x56] [0x61,0x00,0xdd,0x60,0x5a,0x56] [(leaveBlock,leaveInfo)] [(stakeBlock,stakeInfo),(setRateBlock,setRateInfo)] = true := by
  decide +kernel
theorem rejectPast : splits 0x23 [0x60,0xdd,0x60,0x5a,0x56] [0x60,0xde,0x60,0x5a,0x56] [(setRateBlock,setRateInfo)] [(stakeBlock,stakeInfo),(leaveBlock,leaveInfo)] = true := by
  decide +kernel

/-! ### What the layout says -/

/-- No JUMP is one of shared code. -/
theorem rejectNoSites : users.all (fun a => !accepts {cuts with sites := .nil} code a) = true := by decide +kernel
/-- The return address is said to lie one word off at the entry of the body. -/
theorem rejectSite : (cuts.sites.get 0x5a == some 0 &&
    users.all fun a => !accepts {cuts with sites := cuts.sites.put (0x5a+1) 0x5a 1} code a) = true := by decide +kernel

end Verified
