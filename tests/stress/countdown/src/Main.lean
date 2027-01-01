import Tarn

open Tarn.Surface
open scoped Tarn.Surface.WordOps

-- The loop result is a word. Its subtraction from a literal does
-- not give the address checker a constant limit for the next loop.
def fill : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 8 (0 : Nat)
    let mut used := 0
    for j in [0:(loadWord 0 % 4)] do
      used := used + 1
      xs[j] := used
    for i in [0:(4-used)] do
      xs[4+i] := i+1
    return [xs[4],xs[7]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM fill)
plain_kernel dispatch
