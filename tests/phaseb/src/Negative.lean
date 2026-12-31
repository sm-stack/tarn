import ExtraProofs
import Tarn.Tx.Patch
open Tarn.Tx.DAG
set_option maxRecDepth 16000

-- ADD → SUB in the span following SLOAD.
example : accepts Verified.tidied Verified.witness Verified.cuts
    (Verified.code.set 6 0x03) = false := by decide +kernel

-- Redirect the SUB rewrite to the input, losing the storage term.
example : accepts Verified.tidied
    {Verified.witness with rewrite := Verified.witness.rewrite.set 5 2}
    Verified.cuts Verified.code = false := by decide +kernel

-- Cite the calldata word twice in the ADD fact, dropping the load.
example : accepts Verified.tidied
    {Verified.witness with facts := Verified.witness.facts.set 4 (.node ⟨4,.is 3,[3,3]⟩)}
    Verified.cuts Verified.code = false := by decide +kernel

-- Redirect the boundary ID to the input instead of the sum.
example : accepts Verified.tidied {Verified.witness with ids := Verified.witness.ids.set 5 2}
    Verified.cuts Verified.code = false := by decide +kernel

-- Jump over the next diamond to a valid but incorrect JUMPDEST.
example : accepts (entry (diamonds 2)) Diamond2.witness Diamond2.cuts
    (Diamond2.code.set 14 50) = false := by decide +kernel

-- Rewrite the post-join store while leaving both arms intact.
example : accepts (entry (diamonds 2)) Diamond2.witness Diamond2.cuts
    (Diamond2.code.set 57 0x5d) = false := by decide +kernel

-- Drop the topic from the event following the last join.
example : accepts (entry (diamonds 2)) Diamond2.witness Diamond2.cuts
    (Diamond2.code.set 66 0xa0) = false := by decide +kernel

-- Change the loop body store, keeping the back edge intact.
example : (loopEntry increment totals).accepts Totals.witness Totals.cuts
    (Totals.code.set 18 0x5d) Totals.back = false := by decide +kernel

-- Increment the counter instead of decrementing it.
example : (loopEntry increment totals).accepts Totals.witness Totals.cuts
    (Totals.code.set (Totals.back+3) 1) Totals.back = false := by decide +kernel

-- Return only the first word after the loop.
example : (loopEntry increment totals).accepts Totals.witness Totals.cuts
    (Totals.code.set 40 32) Totals.back = false := by decide +kernel

-- Accept an out-of-capacity count.
example : accepts (entry nameWords (some false)) NameWords.witness NameWords.cuts
    (NameWords.code.set 35 5) = false := by decide +kernel

-- Replace CALLDATACOPY with CODECOPY.
example : accepts (entry echoBytes (some true)) EchoBytes.witness EchoBytes.cuts
    (EchoBytes.code.set 66 0x39) = false := by decide +kernel

/-! ### The return buffer where paths meet

A join and the head of a loop have one state for paths that left different
replies. A read of the reply there is refused whatever the code is. -/

theorem rejectStaleJoin {arms g w l code c a b p s goal} (calls : (a.still && b.still) = false)
    (reads : p.deaf = false) : checkWith arms g w l code (.branch c a b p) s goal = false := by
  simp [checkWith,checkFrom,checkIn,calls,reads]

theorem rejectStaleLoop {arms g w l code h body rest s goal} (calls : body.still = false)
    (reads : (body.deaf && rest.deaf) = false) :
    checkWith arms g w l code (.loop h body rest) s goal = false := by
  simp [checkWith,checkFrom,checkIn,calls,reads]

private def staleAt : Flow → Bool
  | .ask _ _ _ (.branch _ a b p) => !(a.still && b.still) && !p.deaf
  | _ => false
example : staleAt (entry staleSize).body = true := by decide +kernel

-- All three reads of a reply count, on any path before the next call.
example : [Flow.read .retSize 0 (.finish []), .reply 0 0 (.finish []), .relay true, .relay false,
    .write false 0 0 (.choose 0 (.finish []) (.relay false)), .branch 0 .pass (.reply 0 0 .pass) (.finish []),
    .loop ⟨0,0,0,0,0,[],[],false⟩ (.reply 0 0 .pass) (.finish [])].all (!·.deaf) = true := by decide +kernel
example : (Flow.ask (.static 0 0) (.words []) 0 (.reply 0 0 (.finish []))).deaf = true := by decide +kernel
-- And every instruction that leaves a reply, a creation and ecrecover too.
example : [Flow.ask (.static 0 0) (.words []) 0 .pass, .closed (.words .ecRecover) [] 0 .pass, .create 0 none (.image []) 0 .pass,
    .read .caller 0 (.choose 0 .pass (.closed (.words .ecRecover) [] 0 .pass))].all (!·.still) = true := by decide +kernel

-- Changed codes of the call before the join: another kind of call, the caller
-- as its address, a value, the jump past the start of the join, and one word
-- more on the stack there.
private def refused (old new : List Nat) : Bool :=
  match patch Notify.code 0 old new with
  | some bs => accepts (entry notify) Notify.witness Notify.cuts Notify.code &&
      !accepts (entry notify) Notify.witness Notify.cuts bs
  | none => false
example : refused [0xf1] [0xf2] = true := by decide +kernel
example : refused [0x85,0x61,0xc3,0x50] [0x33,0x61,0xc3,0x50] = true := by decide +kernel
example : refused [0x5f,0x85,0x61] [0x58,0x85,0x61] = true := by decide +kernel
example : refused [0x60,0x3a,0x56] [0x60,0x3b,0x56] = true := by decide +kernel
example : refused [0x5f,0x50,0x50,0x50,0x5b] [0x5f,0x50,0x50,0x5b,0x5b] = true := by decide +kernel
