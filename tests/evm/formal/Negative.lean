/- Code that asks, copies or ends otherwise than the source says. Each case
   replaces bytes of the checked artifact and is refused where the original
   passes, or keeps the bytes and changes the source. -/
import Statements
import Tarn.Tx.Patch

open Tarn hiding dispatch
open Tarn.Tx Tarn.Tx.DAG

set_option maxRecDepth 16000

/-! ### Sources without a rule -/

-- A handler runs in the model. No contract has one: `tarn_do` refuses it,
-- and the reader has no rule for one written in a plain `do`.
/-- error: Tarn: try is unsupported, reverts must propagate -/
#guard_msgs in
def caught : Query (List Nat) := tarn_do
  try return [1]
  catch _ => return [7]

@[external "handled()(uint256)"]
def handled : Query (List Nat) := do
  try
    let n ← Query.balance 5
    Core.req (n = 0) [1]
    return [n]
  catch _ => return [7]

/-- error: no rule for a handler, a revert must propagate -/
#guard_msgs (substring := true) in
tx_dispatch handles [handled]

def anyWord : Tx (List Nat) := tarn_do
  let i ← Tx.gas
  let w ← Tx.codeWords 5 0 3
  return [(w i).val]

/-- error: the words of a copy of code are read by a literal index -/
#guard_msgs (substring := true) in
tx_dispatch readsAny [] fallback anyWord

def pastEnd : Tx (List Nat) := tarn_do
  let w ← Tx.codeWords 5 0 3
  return [(w 3).val]

/-- error: word 3 of a copy of 3 words -/
#guard_msgs (substring := true) in
tx_dispatch readsPast [] fallback pastEnd

namespace Verified

private def accepts (b : Block) (i : Info) (bs : List Nat) :=
  blockHolds tidied.nodes witness cuts bs infos b i

/-- The patch applies, the arm passes before it and is refused after it. -/
private def refused (b : Block) (i : Info) (old new : List Nat) : Bool :=
  match patch code i.entry.pc old new with
  | some bs => accepts b i code && !accepts b i bs
  | none => false

example : (patch code meterInfo.entry.pc [0x5a] [0x5a]).any (accepts meterBlock meterInfo) = true := by decide +kernel

/-! ### GAS -/

/-- No span holds GAS, or any other instruction that asks: the stock decoder
    does not know them, and EXTCODECOPY ends a span as CODECOPY does. -/
theorem spansStop : ([0x31,0x3b,0x3c,0x3f,0x49,0x5a,0xff].all fun op =>
    width 9 [0x5f,op,0x5f] == 1 && !piece witness.graph [op] 1) = true := by decide +kernel

theorem rejectGasAsZero : refused meterBlock meterInfo [0x5a,0x60,0x04] [0x5f,0x60,0x04] = true := by decide +kernel
theorem rejectGasAsNumber : refused meterBlock meterInfo [0x5a,0x60,0x04] [0x43,0x60,0x04] = true := by decide +kernel
-- The first answer again in place of a second question.
theorem rejectOneGas : refused meterBlock meterInfo [0x5a,0x90,0x5f,0x52] [0x80,0x90,0x5f,0x52] = true := by decide +kernel

/-! ### BALANCE, EXTCODESIZE and EXTCODEHASH -/

theorem rejectBalanceAsHash : refused accountBlock accountInfo [0x31] [0x3f] = true := by decide +kernel
theorem rejectBalanceAsWord : refused accountBlock accountInfo [0x31] [0x35] = true := by decide +kernel
theorem rejectOwnBalance : refused accountBlock accountInfo [0x81,0x31] [0x30,0x31] = true := by decide +kernel
theorem rejectBalanceOfWord : refused accountBlock accountInfo [0x80,0x93,0x10,0x17] [0x5f,0x93,0x10,0x17] = true := by
  decide +kernel
theorem rejectHashAsSize : refused accountBlock accountInfo [0x3f] [0x3b] = true := by decide +kernel
theorem rejectHashAsBalance : refused accountBlock accountInfo [0x3f] [0x31] = true := by decide +kernel
theorem rejectOwnHash : refused accountBlock accountInfo [0x83,0x3f] [0x30,0x3f] = true := by decide +kernel

/-! ### EXTCODECOPY -/

theorem rejectOwnCode : refused codeBlock codeInfo [0x3c] [0x39] = true := by decide +kernel
theorem rejectCalldata : refused codeBlock codeInfo [0x3c] [0x37] = true := by decide +kernel
theorem rejectShortCopy : refused codeBlock codeInfo [0x5f,0x60,0x60,0x92,0x93,0x3c] [0x5f,0x60,0x40,0x92,0x93,0x3c] = true := by
  decide +kernel
theorem rejectCopyTarget : refused codeBlock codeInfo [0x5f,0x60,0x60,0x92,0x93,0x3c] [0x36,0x60,0x60,0x92,0x93,0x3c] = true := by
  decide +kernel
theorem rejectCopyOffset : refused codeBlock codeInfo [0x60,0x24,0x35,0x5f] [0x60,0x04,0x35,0x5f] = true := by decide +kernel
theorem rejectOtherWord : refused codeBlock codeInfo [0x60,0x20,0x51] [0x60,0x40,0x51] = true := by decide +kernel
theorem rejectUnalignedWord : refused codeBlock codeInfo [0x60,0x20,0x51] [0x60,0x21,0x51] = true := by decide +kernel
-- The account under the copy is the caller.
theorem rejectCopyAccount : refused twiceBlock twiceInfo [0x84,0x3c] [0x33,0x3c] = true := by decide +kernel
-- The second question is left out, and the first copy is still in memory.
theorem rejectOneCopy : refused twiceBlock twiceInfo [0x85,0x3c,0x5f,0x51,0x90] [0x50,0x50,0x5f,0x51,0x90] = true := by
  decide +kernel

/-! ### BLOBHASH -/

theorem rejectBlobAsBlock : refused blobBlock blobInfo [0x49] [0x40] = true := by decide +kernel
theorem rejectBlobIndex : refused blobBlock blobInfo [0x60,0x04,0x35,0x49] [0x60,0x05,0x35,0x49] = true := by decide +kernel
theorem rejectBlobFee : refused blobBlock blobInfo [0x35,0x49] [0x50,0x4a] = true := by decide +kernel

/-! ### SELFDESTRUCT -/

theorem rejectReturn : refused closeBlock closeInfo [0x55,0xff] [0x55,0xf3] = true := by decide +kernel
theorem rejectRevert : refused closeBlock closeInfo [0x55,0xff] [0x55,0xfd] = true := by decide +kernel
theorem rejectStop : refused closeBlock closeInfo [0x55,0xff] [0x55,0x00] = true := by decide +kernel
-- ADDRESS stands before the end, over the JUMPDEST of the next method.
theorem rejectHeir : refused closeBlock closeInfo [0x55,0xff,0x5b] [0x55,0x30,0xff] = true := by decide +kernel
theorem rejectLostWrite : refused closeBlock closeInfo [0x5f,0x55,0xff] [0x50,0x5b,0xff] = true := by decide +kernel

/-! ### Nothing crosses a question

The code is the same, and the source asks or writes in another order. -/

private def late : Flow → Flow
  | .look q j (.write t k v p) => .write t k v (.look q j p)
  | .code a off js (.write t k v p) => .write t k v (.code a off js p)
  | .write _ _ _ (.destroys to) => .destroys to
  | .require c d p => .require c d (late p)
  | .read q j p => .read q j (late p)
  | p => p

private def reordered (b : Block) (i : Info) : Bool := late b.body != b.body && accepts b i code && !accepts {b with body := late b.body} i code

theorem rejectLateGas : reordered meterBlock meterInfo = true := by decide +kernel
theorem rejectLateCopy : reordered twiceBlock twiceInfo = true := by decide +kernel
theorem rejectForgottenWrite : reordered closeBlock closeInfo = true := by decide +kernel

private def renamed : Flow → Flow
  | .look q j p => .look q (j+1) p
  | .code a off js p => .code a off js.reverse p
  | .require c d p => .require c d (renamed p)
  | p => p

theorem rejectBinding : accepts {accountBlock with body := renamed accountBlock.body} accountInfo code = false := by decide +kernel
theorem rejectWordOrder : accepts {codeBlock with body := renamed codeBlock.body} codeInfo code = false := by decide +kernel

end Verified

/-! What memory held before a copy is not known after it. The code stores 5
at 0, copies a word of an account's code over it and returns the word at 0. -/
namespace Overwritten

private def entry (out : Nat) : DAG.Entry :=
  ⟨[.num 5,.num 0,.num 9,.wvar 3],.code 2 1 [3] (.finish [out])⟩

private def bytes := [0x60,5,0x5f,0x52, 0x60,32,0x5f,0x5f,0x60,9,0x3c, 0x60,32,0x5f,0xf3]

private def node (i : Nat) (tag : Tarn.Kernel.Tag) : Tarn.Kernel.Entry := .node ⟨i,tag,[]⟩
private def witness : Witness :=
  ⟨(entry 0).nodes,[0,1,2,3],(entry 0).nodes,[0,1,2,3],
   [node 0 (.lit 5),node 1 (.lit 0),node 2 (.lit 9),node 3 (.is 3)],[0,1,2,3]⟩
private def cuts := layout [(0,⟨7,[]⟩),(11,⟨2,[]⟩)]

theorem acceptCopied : accepts (entry 3) witness cuts bytes = true := by decide +kernel
theorem rejectRemembered : accepts (entry 0) witness cuts bytes = false := by decide +kernel

end Overwritten
