/- `simp` rewrites the operands of each question, the state it is asked in and
   what follows the answer. -/
import Tarn.Tx.Questions

namespace Tarn.Tx

variable (a b v g : Nat) (s t : Own) (h : a = b) (e : s = t)
include h e

example (k : Reply → Nat → Run) :
    (.ask (.callcode a v g [a]) s fun r => k r a : Run) = .ask (.callcode b v g [b]) t fun r => k r b := by
  simp only [h,e]

example (k : Reply → Nat → Run) :
    (.ask (.delegate a g [a]) s fun r => k r a : Run) = .ask (.delegate b g [b]) t fun r => k r b := by
  simp only [h,e]

example (k : Nat → Nat → Run) :
    (.ask (.balance a) s fun n => k n a : Run) = .ask (.balance b) t fun n => k n b := by
  simp only [h,e]

example (k : Nat → Nat → Run) :
    (.ask (.codeSize a) s fun n => k n a : Run) = .ask (.codeSize b) t fun n => k n b := by
  simp only [h,e]

example (k : Nat → Nat → Run) :
    (.ask (.codeHash a) s fun n => k n a : Run) = .ask (.codeHash b) t fun n => k n b := by
  simp only [h,e]

example (k : List Nat → Nat → Run) :
    (.ask (.code a) s fun d => k d a : Run) = .ask (.code b) t fun d => k d b := by
  simp only [h,e]

-- GAS has no operand, and the generated rule for `ask` is enough.
example (k : Nat → Nat → Run) :
    (.ask .gas s fun n => k n a : Run) = .ask .gas t fun n => k n b := by
  simp only [h,e]

end Tarn.Tx
