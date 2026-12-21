import Tarn.Tx.Reader

-- The public claim is independent of the optimizer and the layout.
def accumulate : Tarn.Tx.Tx (List Nat) := tarn_do
  let old ← Tarn.Tx.sload 7
  let delta ← Tarn.Core.callWord 0
  let n := Tarn.wxor (Tarn.wadd old delta) 0
  Tarn.Tx.sstore 7 n
  return [n]

plain_kernel accumulate
