import Tarn

open Tarn.Surface
open scoped Tarn.Surface.WordOps

-- The loop result is a word. Its subtraction from a literal does
-- not give the address checker a constant limit for the next loop.
def fill : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    let mut xs := Array.replicate 8 (0 : Nat)
    let mut used := 1
    for j in [0:(loadWord 0 % 4)] do
      used := used + 1
      xs[j] := used
    for i in [0:(5-used)] do
      xs[4+i] := i+1
    -- The minuend can be variable too. Starting at one makes this
    -- subtraction safe to execute even on empty calldata.
    for i in [0:(used-1)] do
      xs[i] := i+7
    -- Subtraction cannot wrap, but the fifth turn would access index 8.
    -- The out-of-range write must leave cell zero unchanged.
    for i in [0:(5-(used % 2))] do
      xs[4+i] := xs[4+i]+1
    return [xs[4],xs[7],xs[0]]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM fill)
plain_kernel dispatch
