import Tarn

open Tarn.Surface
open scoped Tarn.Surface.WordOps

-- Ordinary Flow does not carry the loop test into the table read.
-- Even a concrete subtraction needs the guarded, padded table.
def sumTable : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let values : Array Nat := #[3, 5, 7, 11, 13]
    let mut total := 0
    for i in [0:(6 - 1)] do
      total := total + values[i]
    return [total]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM sumTable)
plain_kernel dispatch
