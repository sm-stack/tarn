/- Code that calls, sizes or copies something other than the source says.
   Each case replaces bytes of the checked artifact and is refused where the
   original passes, or keeps the bytes and changes the order in the source. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

/-- error: expected a Tx without arguments -/
#guard_msgs in
tx_dispatch wrongDoor [] receive pay

/-- error: an entry has a method, receive or fallback -/
#guard_msgs in
tx_dispatch nothing []

-- The buffer holds the second reply when the first is read.
def stale : Tx (List Nat) := tarn_do
  let a ← Tx.call 5 0 9 []
  let b ← Tx.call 6 0 9 []
  succeed b
  relay a.2

/-- error: a reply is read after another call replaced it -/
#guard_msgs (substring := true) in
tx_dispatch readsStale [] fallback stale

-- A turn that calls replaces the reply for the next one and for the rest.
def staleAfter : Tx (List Nat) := tarn_do
  let a ← Tx.call 5 0 9 []
  for i in [0:3] do
    let r ← Tx.call i 0 9 []
    succeed r
  relay a.2

/-- error: a reply from before a loop is read in it or after it, and the loop makes a call -/
#guard_msgs (substring := true) in
tx_dispatch readsAfter [] fallback staleAfter

def staleInside : Tx (List Nat) := tarn_do
  let a ← Tx.call 5 0 9 []
  for i in [0:3] do
    let n ← replySize a.2
    let r ← Tx.call i 0 n []
    succeed r
  return []

/-- error: a reply from before a loop is read in it or after it, and the loop makes a call -/
#guard_msgs (substring := true) in
tx_dispatch readsInside [] fallback staleInside

namespace Verified

private def accepts (b : Block) (i : Info) (bs : List Nat) :=
  blockHolds tidied.nodes witness cuts bs infos b i

/-- The patch applies past `pc`, the arm passes before it and is refused after it. -/
private def refusedAt (pc : Nat) (b : Block) (i : Info) (old new : List Nat) : Bool :=
  match patch code pc old new with
  | some bs => accepts b i code && !accepts b i bs
  | none => false

private def refused (b : Block) (i : Info) := refusedAt i.entry.pc b i

example : (patch code payInfo.entry.pc [0xf1] [0xf1]).any (accepts payBlock payInfo) = true := by decide +kernel

/-! ### CALL -/

theorem rejectCallAsCallcode : refused payBlock payInfo [0xf1] [0xf2] = true := by decide +kernel
theorem rejectCallAsBalance : refused payBlock payInfo [0xf1] [0x31] = true := by decide +kernel
theorem rejectCallGas : refused payBlock payInfo [0x61,0xc3,0x50,0xf1] [0x61,0xc3,0x51,0xf1] = true := by decide +kernel
-- The value and the address change places.
theorem rejectCallOperands : refused payBlock payInfo [0x84,0x88,0x61,0xc3,0x50] [0x88,0x84,0x61,0xc3,0x50] = true := by
  decide +kernel
-- An output window, input nobody asked for, and an address of all 32 bytes.
theorem rejectCallOutput : refused sendBlock sendInfo [0x5f,0x5f,0x60,0x40,0x5f] [0x30,0x5f,0x60,0x40,0x5f] = true := by
  decide +kernel
theorem rejectCallLength : refused sendBlock sendInfo [0x5f,0x5f,0x60,0x40,0x5f] [0x5f,0x5f,0x60,0x20,0x5f] = true := by
  decide +kernel
theorem rejectCallInput : refused sendBlock sendInfo [0x60,0x44,0x35,0x60,0x20,0x52] [0x60,0x24,0x35,0x60,0x20,0x52] = true := by
  decide +kernel
theorem rejectWideAddress : refused sendBlock sendInfo [0x80,0x94,0x10,0x17] [0x5f,0x94,0x10,0x17] = true := by
  decide +kernel
-- Status zero goes on.
theorem rejectIgnoredFailure : refused sendBlock sendInfo [0xf1,0x61,0x02,0x48,0x57,0x5f,0x5f,0xfd] [0xf1,0x61,0x02,0x48,0x57,0x5b,0x5b,0x5b] = true := by
  decide +kernel

/-! ### CALLCODE and DELEGATECALL -/

theorem rejectCallcodeAsCall : refused borrowBlock borrowInfo [0xf2] [0xf1] = true := by decide +kernel
theorem rejectCallcodeOperands : refused borrowBlock borrowInfo [0x84,0x88,0x87,0xf2] [0x88,0x84,0x87,0xf2] = true := by
  decide +kernel
theorem rejectSelector : refused borrowBlock borrowInfo [0x77,0x16,0x02,0xf7] [0x77,0x16,0x02,0xf8] = true := by decide +kernel
theorem rejectSelectorOffset : refused borrowBlock borrowInfo [0x60,0x44,0x60,0x1c] [0x60,0x44,0x60,0x1b] = true := by
  decide +kernel
theorem rejectTypedLength : refused borrowBlock borrowInfo [0x60,0x44,0x60,0x1c] [0x60,0x43,0x60,0x1c] = true := by
  decide +kernel

theorem rejectDelegateAsCallcode : refused forwardDoneBlock forwardDoneInfo [0xf4] [0xf2] = true := by decide +kernel
theorem rejectDelegateOperands : refused forwardDoneBlock forwardDoneInfo [0x84,0x87,0x36,0x5f,0x5f,0x37] [0x87,0x84,0x36,0x5f,0x5f,0x37] = true := by
  decide +kernel
theorem rejectShortForward : refused forwardDoneBlock forwardDoneInfo [0x36,0x5f,0x5f,0x37,0xf4] [0x34,0x5f,0x5f,0x37,0xf4] = true := by
  decide +kernel
theorem rejectShiftedForward : refused forwardDoneBlock forwardDoneInfo [0x36,0x5f,0x5f,0x37,0xf4] [0x36,0x59,0x5f,0x37,0xf4] = true := by
  decide +kernel

/-! ### STATICCALL and EXTCODESIZE

`W - 1` is the gas of a closed call alone. The words at the top of the code
hold `W - 2`, and `sum` takes it from the stack. -/

/-- The block that the code starts with. -/
private def refusedFirst (old new : List Nat) : Bool := match program,blocks with
  | b::_,(_,i)::_ => refused b i old new
  | _,_ => false

theorem rejectClosedGas : refusedFirst ((0x7f :: Tarn.bytesOf 32 (Tarn.W-2)) ++ [0x5f,0x19])
    ((0x7f :: Tarn.bytesOf 32 (Tarn.W-1)) ++ [0x5f,0x19]) = true := by decide +kernel
-- The other of the two gas operands on the stack is `W - 1`.
theorem rejectStaticGas : refused sumBlock sumInfo [0x86,0x86,0xfa] [0x86,0x85,0xfa] = true := by decide +kernel
theorem rejectStaticAsDelegate : refused sumBlock sumInfo [0x86,0xfa] [0x86,0xf4] = true := by decide +kernel
theorem rejectStaticAddress : refused sumBlock sumInfo [0x86,0x86,0xfa] [0x85,0x86,0xfa] = true := by decide +kernel
theorem rejectCodeHash : refused sumBlock sumInfo [0x3b] [0x3f] = true := by decide +kernel
theorem rejectOtherCodeSize : refused sumBlock sumInfo [0x82,0x3b] [0x30,0x3b] = true := by decide +kernel
theorem rejectOwnCodeSize : refused sumBlock sumInfo [0x3b] [0x38] = true := by decide +kernel

-- The same bytes, and a source in which the size is another word.
private def renamed : Flow → Flow
  | .look q j p => .look q (j+1) p
  | .require c d p => .require c d (renamed p)
  | p => p

theorem rejectSizeBinding : renamed sumBlock.body ≠ sumBlock.body ∧
    accepts {sumBlock with body := renamed sumBlock.body} sumInfo code = false := by decide +kernel

/-! ### What is read of a reply -/

theorem rejectSkippedCopy : refused sumDoneBlock sumDoneInfo [0x90,0x5f,0x3e,0x5f,0x51] [0x90,0x50,0x50,0x5f,0x51] = true := by decide +kernel
theorem rejectCopyOffset : refused sendBlock sendInfo [0x60,0x20,0x5f,0x5f,0x3e] [0x60,0x20,0x59,0x5f,0x3e] = true := by
  decide +kernel
theorem rejectCopyLength : refused sendBlock sendInfo [0x60,0x20,0x5f,0x5f,0x3e] [0x60,0x1f,0x5f,0x5f,0x3e] = true := by
  decide +kernel
theorem rejectCopyTarget : refused sumDoneBlock sumDoneInfo [0x60,0x24,0x35,0x60,0x20,0x90,0x5f,0x3e]
    [0x60,0x24,0x35,0x60,0x20,0x90,0x59,0x3e] = true := by decide +kernel
theorem rejectCalldataCopy : refused sumDoneBlock sumDoneInfo [0x90,0x5f,0x3e] [0x90,0x5f,0x37] = true := by decide +kernel
theorem rejectReplySize : refused sumDoneBlock sumDoneInfo [0x3d,0x60,0x20,0x11,0x60,0x8d,0x57,0x60,0x24]
    [0x36,0x60,0x20,0x11,0x60,0x8d,0x57,0x60,0x24] = true := by decide +kernel

-- The code puts what `borrow` does with the reply at 110, before `borrow`.
theorem rejectRelayedRevert : refusedAt 110 borrowDoneBlock borrowDoneInfo [0xf3] [0xfd] = true := by decide +kernel
theorem rejectReturnedFailure : refused payFailedBlock payFailedInfo [0xfd] [0xf3] = true := by decide +kernel
theorem rejectRelayLength : refusedAt 110 borrowDoneBlock borrowDoneInfo [0x3e,0x3d,0x5f,0xf3] [0x3e,0x36,0x5f,0xf3] = true := by
  decide +kernel
theorem rejectRelayOffset : refusedAt 110 borrowDoneBlock borrowDoneInfo [0x5b,0x3d,0x5f,0x5f,0x3e] [0x5b,0x3d,0x59,0x5f,0x3e] = true := by
  decide +kernel

/-! ### Nothing crosses a call

`pay` writes its count, calls, and reads the count again. Here the code is
the same and the source reads or writes on the other side of the call. -/

private def early : Flow → Flow
  | .ask q x j p => .read (.slot 1) (j+4) (.ask q x j p)
  | .require c d p => .require c d (early p)
  | .read q j p => .read q j (early p)
  | .write t k v p => .write t k v (early p)
  | p => p

private def late : Flow → Flow
  | .write t k v (.ask q x j p) => .ask q x j (.write t k v p)
  | .require c d p => .require c d (late p)
  | .read q j p => .read q j (late p)
  | p => p

theorem rejectEarlyRead : early payBlock.body ≠ payBlock.body ∧ accepts {payBlock with body := early payBlock.body} payInfo code = false := by
  decide +kernel
theorem rejectLateWrite : late payBlock.body ≠ payBlock.body ∧ accepts {payBlock with body := late payBlock.body} payInfo code = false := by
  decide +kernel

/-- The reads of storage in what `fuse` leaves. -/
private def loads : Flow → Nat
  | .read (.slot _) _ p => loads p + 1
  | .read _ _ p | .alias _ _ p | .arg _ _ p | .write _ _ _ p | .require _ _ p | .ask _ _ _ p | .reply _ _ p
  | .method p => loads p
  | .choose _ a b => loads a + loads b
  | _ => 0

/-- `around` reads its slot again after a STATICCALL, which `fuse` answers
    with the word it has, and `pay` after a CALL, which may have changed it. -/
theorem onlyStaticKeeps : loads aroundBlock.body = 1 ∧ loads payBlock.body = 2 := by decide +kernel

end Verified

/-! The same with the code changed. A contract that calls and returns its
slot 0, assembled by hand once in order and once with the SLOAD first. -/
namespace Hoisted

private def entry : DAG.Entry :=
  ⟨[.num 5,.num 0,.num 9,.wvar 3,.wvar 4],
   .ask (.call 0 1 2) (.words []) 3 (.read (.slot 1) 4 (.finish [4]))⟩

private def call := [0x5f,0x5f,0x5f,0x5f,0x5f,0x60,5,0x60,9,0xf1,0x50]
private def answer := [0x5f,0x52,0x60,32,0x5f,0xf3]
private def inOrder := call ++ [0x5f,0x54] ++ answer
private def hoisted := [0x5f,0x54] ++ call ++ answer

private def node (i : Nat) (tag : Tarn.Kernel.Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨entry.nodes,[0,1,2,3,4],entry.nodes,[0,1,2,3,4],
   [node 0 (.lit 5),node 1 (.lit 0),node 2 (.lit 9),node 3 (.is 3),node 4 (.is 4)],[0,1,2,3,4]⟩

private def cuts := layout [(0,⟨7,[]⟩),(10,⟨2,[]⟩),(13,⟨4,[]⟩)]

theorem acceptInOrder : accepts entry witness cuts inOrder = true := by decide +kernel

/-- Whatever cuts are proposed: the code has no call where the source has
    its first effect. -/
theorem rejectHoisted (spans : List (Nat × Span)) :
    spans ∈ (List.range 20).map (fun n => [(0,⟨n,[]⟩),(10,⟨2,[]⟩),(13,⟨4,[]⟩)]) →
    accepts entry witness (layout spans) hoisted = false := by
  revert spans
  decide +kernel

end Hoisted

/-! A CALL whose address no mask cuts. The machine is stuck at an address
above 2^160, so there has to be a reason why it is none. CALLER is one and
ORIGIN, which the model does not bound, is not. The two contracts differ in
that opcode alone. -/
namespace Narrowed

private def entry (q : DAG.Read) : DAG.Entry :=
  ⟨[.wvar 0,.num 0,.num 9,.wvar 3],.read q 0 (.ask (.call 0 1 2) (.words []) 3 (.finish [1]))⟩

private def runtime (op : Nat) := [op,0x5f,0x5f,0x5f,0x5f,0x5f,0x85,0x60,9,0xf1,0x50,0x5f,0x5f,0x52,0x60,32,0x5f,0xf3]

private def node (i : Nat) (tag : Tarn.Kernel.Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨(entry .caller).nodes,[0,1,2,3],(entry .caller).nodes,[0,1,2,3],
   [node 0 (.is 0),node 1 (.lit 0),node 2 (.lit 9),node 3 (.is 3)],[0,1,2,3]⟩
private def cuts := layout [(0,⟨0,[]⟩),(1,⟨7,[]⟩),(10,⟨6,[]⟩)]

theorem acceptCaller : accepts (entry .caller) witness cuts (runtime 0x33) = true := by decide +kernel
theorem rejectOrigin : accepts (entry .origin) witness cuts (runtime 0x32) = false := by decide +kernel
/-- With the fact given, ORIGIN passes too: nothing else is wrong with it. -/
theorem onlyFact :
    checkFrom none (entry .origin).nodes witness cuts (runtime 0x32)
      (.ask (.call 0 1 2) (.words []) 3 (.finish [1])) [0] ⟨1,[.is 0],.nil⟩ none = true ∧
    checkFrom none (entry .origin).nodes witness cuts (runtime 0x32)
      (.ask (.call 0 1 2) (.words []) 3 (.finish [1])) [] ⟨1,[.is 0],.nil⟩ none = false := by decide +kernel

-- A creation answers with an address. What GAS says is none, and the word
-- after the address may be 2^160. Nothing cuts what is called.
private def child (f : Flow → Flow) (to : Nat) : DAG.Entry :=
  ⟨[.wvar 0,.num 0,.num 9,.num 1,.op .add [3,0],.wvar 5],f (.ask (.call to 1 2) (.words []) 5 (.finish [1]))⟩
private def create : Flow → Flow := .create 1 none (.plain (.words [])) 0
private def rest := (runtime 0).drop 1
private def born (to : Nat) : Witness :=
  ⟨(child create to).nodes,[0,1,2,3,4,5],(child create to).nodes,[0,1,2,3,4,5],
   [node 0 (.is 0),node 1 (.lit 0),node 2 (.lit 9),node 3 (.lit 1),.node ⟨4,.is 4,[3,0]⟩,node 5 (.is 5)],[0,1,2,3,4,5]⟩
private def next := layout [(0,⟨3,[]⟩),(4,⟨9,[4]⟩),(16,⟨6,[]⟩)]

theorem acceptChild : accepts (child create 0) (born 0) (layout [(0,⟨3,[]⟩),(4,⟨7,[]⟩),(13,⟨6,[]⟩)])
    ([0x5f,0x5f,0x5f,0xf0] ++ rest) = true := by decide +kernel
theorem rejectGasAsChild : accepts (child (.look .gas 0) 0) (born 0) cuts ([0x5a] ++ rest) = false ∧
    checkFrom none (child create 0).nodes (born 0) cuts ([0x5a] ++ rest)
      (.ask (.call 0 1 2) (.words []) 5 (.finish [1])) [0] ⟨1,[.is 0],.nil⟩ none = true := by decide +kernel
/-- With the fact given the code passes, so nothing else is wrong with it. -/
theorem rejectAfterChild :
    let code := [0x5f,0x5f,0x5f,0xf0,0x60,1,0x01] ++ rest
    let call : Flow := .ask (.call 4 1 2) (.words []) 5 (.finish [1])
    accepts (child create 4) (born 4) next code = false ∧
    checkFrom none (child create 4).nodes (born 4) next code call [4] ⟨4,[.is 0],.nil⟩ none = true ∧
    checkFrom none (child create 4).nodes (born 4) next code call [0] ⟨4,[.is 0],.nil⟩ none = false := by decide +kernel

end Narrowed
