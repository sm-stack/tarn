import Tarn
/- Codes that revert with something other than the source's error, and
   sources that name another error than the code has. The original passes
   each check that refuses the change. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

namespace Verified

private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  stands tidied.nodes witness cuts code infos b i old && refuses tidied.nodes witness cuts code infos b i old new

/-- The same for the code of `Paused()`, which stands ahead of the methods
    that jump there. -/
private def refusedAhead (b : Block) (i : Info) (old new : List Nat) : Bool :=
  blockHolds tidied.nodes witness cuts code infos b i &&
    (patch code 0 old new).any fun bs => !blockHolds tidied.nodes witness cuts bs infos b i

/-! ### The code -/

theorem rejectSelector : refused withdrawBlock withdrawInfo [0x63,0x99,0x4f,0xec,0xf5] [0x63,0x99,0x4f,0xec,0xf4] = true := by
  decide +kernel
/-- The other error of the same method. -/
theorem rejectOtherError : refusedAhead withdrawBlock withdrawInfo [0x63,0x1c,0xdd,0xe6,0x7b] [0x63,0x99,0x4f,0xec,0xf5] = true := by
  decide +kernel
theorem rejectSwappedWords : refused withdrawBlock withdrawInfo [0x60,0x20,0x52,0x91,0x60,0x40,0x52] [0x60,0x40,0x52,0x91,0x60,0x20,0x52] = true := by
  decide +kernel
theorem rejectMissingWord : refused withdrawBlock withdrawInfo [0x91,0x60,0x40,0x52,0x60,0x44] [0x91,0x60,0x60,0x52,0x60,0x44] = true := by
  decide +kernel
/-- The selector is not at the start of its word. -/
theorem rejectOffset : refused withdrawBlock withdrawInfo [0x60,0x44,0x60,0x1c,0xfd] [0x60,0x44,0x5f,0x5b,0xfd] = true := by decide +kernel
theorem rejectShortData : refused withdrawBlock withdrawInfo [0x60,0x44,0x60,0x1c,0xfd] [0x60,0x24,0x60,0x1c,0xfd] = true := by
  decide +kernel
theorem rejectLongData : refusedAhead withdrawBlock withdrawInfo [0x60,0x04,0x60,0x1c,0xfd] [0x60,0x24,0x60,0x1c,0xfd] = true := by
  decide +kernel
theorem rejectReturn : refused withdrawBlock withdrawInfo [0x60,0x44,0x60,0x1c,0xfd] [0x60,0x44,0x60,0x1c,0xf3] = true := by decide +kernel
theorem rejectNoData : refused withdrawBlock withdrawInfo [0x60,0x44,0x60,0x1c,0xfd] [0x5f,0x5f,0x5b,0x5b,0xfd] = true := by decide +kernel
/-- The limit where the element should be, from inside a turn. -/
theorem rejectTurn : refused sumBlock sumInfo [0x60,0x44,0x60,0x1c,0xfd] [0x60,0x44,0x60,0x3c,0xfd] = true := by decide +kernel
/-- An error where the source has none. -/
theorem rejectAddedError : refused withdrawPlainBlock withdrawPlainInfo [0x5f,0x5f,0xfd] [0x36,0x5f,0xfd] = true := by decide +kernel

/-! Checks that fail with the same bytes share the code that reverts. -/

/-- PUSH1 of the arm that reverts with this error, from byte `n` on, JUMPI. -/
private def jump (n : Nat) (selector : List Nat) : List Nat :=
  match find (0x5b :: 0x63 :: selector) code 0 n with
  | some pc => [0x60,pc,0x57]
  | none => []

private def paused := [0x1c,0xdd,0xe6,0x7b]
private def short := [0x99,0x4f,0xec,0xf5]

/-- `Paused()` is there once, and two methods jump to it. -/
theorem shared : (find paused code 0 0).any (fun i => find paused code 0 (i+1) == none) ∧
    (find (jump 0 paused) code 0 0).any (fun i => (find (jump 0 paused) code 0 (i+1)).isSome) := by decide +kernel
-- It stands ahead of the two methods.
theorem rejectSharedSelector : (match patch code 0 (0x63 :: paused) (0x63 :: short) with
    | some bs => [(withdrawBlock,withdrawInfo),(depositBlock,depositInfo)].all fun (b,i) =>
        blockHolds tidied.nodes witness cuts code infos b i && !blockHolds tidied.nodes witness cuts bs infos b i
    | none => false) = true := by decide +kernel
theorem rejectSharedWords : refused rangeBlock rangeInfo [0x60,0x20,0x52,0x60,0x40,0x52] [0x60,0x40,0x52,0x60,0x20,0x52] = true := by
  decide +kernel
/-- `withdraw` jumps to the error of `range`, whose stack is another. -/
theorem rejectOtherArm : refused withdrawBlock withdrawInfo (jump 0 paused) (jump 0 short) = true := by decide +kernel

/-! ### The source -/

private def retell (f : Input → Input) : Flow → Flow
  | .revert x => .revert (f x)
  | .require i d p => .require i d (retell f p)
  | .read q j p => .read q j (retell f p)
  | .write t x y p => .write t x y (retell f p)
  | .choose i a b => .choose i (retell f a) (retell f b)
  | p => p

private def tells (f : Input → Input) : Bool :=
  blockHolds tidied.nodes witness cuts code infos {rangeBlock with body := retell f rangeBlock.body} rangeInfo

theorem sameError : tells id = true := by decide +kernel
theorem rejectSwapped : tells (fun | .typed s xs => .typed s xs.reverse | x => x) = false := by decide +kernel
theorem rejectDropped : tells (fun | .typed s xs => .typed s (xs.take 1) | x => x) = false := by decide +kernel
theorem rejectPlainWords : tells (fun | .typed s xs => .words (s::xs) | x => x) = false := by decide +kernel
theorem rejectRenamed : tells (fun | .typed _ xs => .typed (xs.headD 0) xs | x => x) = false := by decide +kernel
/-- A node that the graph does not have. -/
theorem rejectUnknownWord :
    tells (fun | .typed s _ => .typed s [tidied.nodes.length,0] | x => x) = false := by decide +kernel

end Verified

/-! ### What `error!` and the reader refuse -/

/-- error: Solidity reserves the name Panic -/
#guard_msgs in error! Panic (code : U256)

/-- error: Solidity reserves the name Error -/
#guard_msgs in error! Error

namespace Refused
open Tarn.Tx

def loose : Tx (List Nat) := tarn_do
  let x ← Core.callWord 0
  if x = 0 then
    return [1]
  else
    throw [1,2,3]

/-- error: a revert has no data, that of an error! or bytes -/
#guard_msgs (substring := true) in
contract looseEntry [] fallback loose
end Refused
