/- A full word can be copied at zero. Without a bound that copy uses up
   the address space and there is no room for a second one. -/
import Tarn.Tx.Buffer

namespace Test.Tx.RawCopy
open Tarn.Tx.DAG

example : rawRoom 1 7 [] = true := by decide
example : rawRoom 2 7 [] = false := by decide
example : rawRoom (1 + copyBound (bare []) [] 7) 8 [8] = false := by decide
example : rawRoom (1 + copyBound (bare []) [7] 7) 8 [8] = true := by decide
example : rawRoom 33 7 [8] = false := by decide

end Test.Tx.RawCopy
