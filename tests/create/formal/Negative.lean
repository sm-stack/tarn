/- Code that makes another contract than the source says. Each case replaces
   bytes of the checked artifact and is refused where the original passes,
   or keeps the bytes and changes the source. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

/-! ### Sources without a rule -/

def Other.code : List Nat := [0x5f,0x5f,0xf3]

def twoImages : Tx (List Nat) := tarn_do
  let r ← Tx.create 0 none (embed Child.code [])
  let q ← Tx.create 0 none (embed Other.code [])
  return [r.1, q.1]

/-- error: an entry embeds one initcode -/
#guard_msgs in
tx_dispatch embedsTwo [] fallback twoImages

def called : Tx (List Nat) := tarn_do
  let r ← Tx.call 5 0 0 (embed Child.code [])
  return [if r.1 then 1 else 0]

/-- error: the input of a call is wordsBytes, callData, what Tx.forward gives or all of calldata, not embed Child.code [] -/
#guard_msgs (substring := true) in
tx_dispatch embedsCall [] fallback called

def literal : Tx (List Nat) := tarn_do
  let r ← Tx.create 0 none (embed [0x5f,0x5f,0xf3] [])
  return [r.1]

/-- error: embedded initcode is a definition of its own, not [95, 95, 243] -/
#guard_msgs in
tx_dispatch embedsLiteral [] fallback literal

namespace Verified

private def accepts (a : Arm) (bs : List Nat) :=
  check tidied.nodes witness cuts bs a.1 a.2 none

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (a : Arm) (old new : List Nat) : Bool :=
  match patch code a.2.pc old new with
  | some bs => accepts a code && !accepts a bs
  | none => false

example : (patch code childArm.2.pc [0xf5] [0xf5]).any (accepts childArm) = true := by decide +kernel

/-! ### The instruction -/

/-- No span holds a creation: the stock decoder does not know it. -/
theorem spansStop : ([0xf0,0xf5].all fun op =>
    width 9 [0x5f,op,0x5f] == 1 && !piece witness.graph [op] 1) = true := by decide +kernel

theorem rejectCreate2AsCreate : refused childArm [0x5f,0x39,0xf5] [0x5f,0x39,0xf0] = true := by decide +kernel
theorem rejectCreateAsCreate2 : refused plainArm [0x91,0xf0] [0x91,0xf5] = true := by decide +kernel
theorem rejectCreateAsLog : refused plainArm [0x91,0xf0] [0x91,0xa1] = true := by decide +kernel
theorem rejectSalt : refused childArm [0x60,0x04,0x35,0x60,0x3a] [0x60,0x24,0x35,0x60,0x3a] = true := by decide +kernel
theorem rejectValue : refused childArm [0x5f,0x5f,0x60,0x1a] [0x5f,0x47,0x60,0x1a] = true := by decide +kernel
theorem rejectLostValue : refused plainArm [0x34,0x60,0x04] [0x5f,0x60,0x04] = true := by decide +kernel

/-! ### The initcode -/

theorem rejectOffset : refused childArm [0x5f,0x5f,0x60,0x1a] [0x59,0x5f,0x60,0x1a] = true := by decide +kernel
theorem rejectLength : refused childArm [0x60,0x3a,0x5f] [0x60,0x39,0x5f] = true := by decide +kernel
theorem rejectImageOffset : refused childArm [0x61,0x01,0x46] [0x61,0x01,0x45] = true := by decide +kernel
theorem rejectImageLength : refused childArm [0x60,0x1a,0x61] [0x60,0x19,0x61] = true := by decide +kernel
theorem rejectImageTarget : refused childArm [0x61,0x01,0x46,0x5f] [0x61,0x01,0x46,0x59] = true := by
  decide +kernel
theorem rejectImageOfCalldata : refused childArm [0x5f,0x39,0xf5] [0x5f,0x37,0xf5] = true := by decide +kernel
theorem rejectNoImage : refused childArm [0x5f,0x39,0xf5] [0x50,0x50,0xf5] = true := by decide +kernel
theorem rejectArgument : refused childArm [0x60,0x24,0x35,0x60,0x1a] [0x60,0x04,0x35,0x60,0x1a] = true := by decide +kernel
theorem rejectArgumentPlace : refused childArm [0x60,0x1a,0x52] [0x60,0x1b,0x52] = true := by decide +kernel
theorem rejectWords : refused plainArm [0x60,0x20,0x52,0x5f] [0x60,0x21,0x52,0x5f] = true := by decide +kernel
theorem rejectWordsLength : refused plainArm [0x60,0x40,0x91] [0x60,0x20,0x91] = true := by decide +kernel
theorem rejectOtherImage : (accepts childArm code &&
    !check tidied.nodes witness {cuts with image := cuts.image - 1} code childArm.1 childArm.2 none) = true := by
  decide +kernel

-- The runtime theorem names the bytes behind the code. Others are refuted
-- there, since no check of the code can see them.
theorem imageBytes : Child.code.length = cuts.image ∧ ∀ b ∈ Child.code, b < 256 := by decide +kernel

/-! ### After it -/

-- The argument is written again for the second creation. That it was in
-- memory before the first one does not count.
theorem rejectKeptMemory : refused twinsArm [0x90,0x60,0x1a,0x52] [0x90,0x80,0x50,0x50] = true := by decide +kernel
theorem rejectReplySize : refused twinsArm [0xf5,0x3d] [0xf5,0x36] = true := by decide +kernel
theorem rejectOneCreation : refused twinsArm [0x5f,0x39,0xf5] [0x5f,0x39,0x50] = true := by decide +kernel
-- The count from before the creation is still on no stack, and slot 1 is
-- another word.
theorem rejectOtherSlot : refused saltedMadeArm [0x5f,0x54,0x90] [0x59,0x54,0x90] = true := by decide +kernel

/-! ### Nothing crosses a creation

The code is the same, and the source writes, reads or creates in another
order. -/

private def moved : Flow → Flow
  | .write t k v (.create a salt x j p) => .create a salt x j (.write t k v p)
  | .create a salt x j (.create b s y i (.read q r p)) => .create a salt x j (.read q r (.create b s y i p))
  | .require c d p => .require c d (moved p)
  | .read q j p => .read q j (moved p)
  | p => p
private def swapped : Flow → Flow
  | .create a salt x j (.create b s y i p) => .create b s y i (.create a salt x j p)
  | .require c d p => .require c d (swapped p)
  | p => p
private def renamed : Flow → Flow
  | .create a salt x j p => .create a salt x (j+1) p
  | .require c d p => .require c d (renamed p)
  | p => p

private def changed (f : Flow → Flow) (a : Arm) : Bool :=
  f a.1 != a.1 && accepts a code && !accepts (f a.1,a.2) code

theorem rejectLateWrite : changed moved saltedArm = true := by decide +kernel
theorem rejectEarlySize : changed moved twinsArm = true := by decide +kernel
theorem rejectSwapped : changed swapped twinsArm = true := by decide +kernel
theorem rejectBinding : changed renamed childArm = true := by decide +kernel

/-- After a join that one path reaches with a creation, no reply is read
    before the next call, whatever the code is. -/
theorem rejectJoined {arms g w l code c a salt x j p b n r s goal} :
    checkWith arms g w l code (.branch c (.create a salt x j p) b (.read .retSize n r)) s goal = false := by
  simp [checkWith,checkFrom,Flow.still,Flow.deaf]

end Verified

/-! A creation from words leaves memory as it was, and what is stored after it
counts. A read is not made before it. Assembled by hand: slot 0 is read after a creation whose
one word of initcode is 5. -/
namespace Hoisted

private def entry (out : Nat) : DAG.Entry :=
  ⟨[.num 5,.num 0,.wvar 2,.wvar 3],.create 1 none (.plain (.words [0])) 2 (.read (.slot 1) 3 (.finish [out]))⟩

private def words := [0x60,5,0x5f,0x52, 0x60,32,0x5f,0x5f]
private def answer := [0x5f,0x52,0x60,32,0x5f,0xf3]
private def inOrder := words ++ [0xf0,0x50, 0x5f,0x54] ++ answer
private def hoisted := [0x5f,0x54] ++ words ++ [0xf0,0x50] ++ answer
/-- Returns the word at 0 as the creation left it. -/
private def remembered := words ++ [0xf0,0x50, 0x5f,0x54,0x50, 0x60,32,0x5f,0xf3]
/-- The same, after the new address was stored over it. -/
private def overwritten := words ++ [0xf0,0x5f,0x52, 0x5f,0x54,0x50, 0x60,32,0x5f,0xf3]

private def node (i : Nat) (tag : Tarn.Kernel.Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨(entry 3).nodes,[0,1,2,3],(entry 3).nodes,[0,1,2,3],
   [node 0 (.lit 5),node 1 (.lit 0),node 2 (.is 2),node 3 (.is 3)],[0,1,2,3]⟩
private def cuts := layout [(0,⟨6,[]⟩),(9,⟨2,[]⟩),(12,⟨4,[]⟩)]

theorem acceptInOrder : accepts (entry 3) witness cuts inOrder = true := by decide +kernel
theorem rejectHoisted (spans : List (Nat × Span)) :
    spans ∈ (List.range 20).map (fun n => [(0,⟨n,[]⟩),(11,⟨2,[]⟩),(12,⟨4,[]⟩)]) →
    accepts (entry 3) witness (layout spans) hoisted = false := by
  revert spans
  decide +kernel
theorem acceptRemembered :
    accepts (entry 0) witness (layout [(0,⟨6,[]⟩),(9,⟨2,[]⟩),(12,⟨3,[]⟩)]) remembered = true := by decide +kernel
theorem rejectOverwritten (spans : List (Nat × Span)) :
    spans ∈ (List.range 6).map (fun n => [(0,⟨6,[]⟩),(9,⟨3,[]⟩),(13,⟨n,[]⟩)]) →
    accepts (entry 0) witness (layout spans) overwritten = false := by
  revert spans
  decide +kernel

end Hoisted
