/- Bounds for storage fields, code and return data. -/
import Tarn.Tx.Calls
import Tarn.Proof.TypedBounds

namespace Tarn.Tx

theorem fieldOf_lt (shift mask : Nat) {w : Nat} (hw : w < W) : fieldOf shift mask w < W :=
  Nat.lt_of_le_of_lt Nat.and_le_left (Kernel.wshr_lt shift hw)

theorem codeWord_lt (bs : List Nat) (off i : Nat) : codeWord bs off i < W := Kernel.loadWord_lt _ _

theorem replyAt_lt (data : List Nat) (off : Nat) : replyAt data off < W := Kernel.loadWord_lt _ _

end Tarn.Tx
