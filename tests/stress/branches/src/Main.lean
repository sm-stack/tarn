import Tarn

open Tarn.Surface
open scoped Tarn.Surface.WordOps

def weight (level : Nat) : Pure Nat := tarn_do
  if Tarn.wlt 2 level == 1 then
    if level == 4 then return 4369
    else return 8738
  else
    if level == 2 then return 13107
    else return 7

-- Specializing the value alone would invalidate its bound.
def dependent (i : Nat) : Pure Nat :=
  if i = 2 then tarn_do return (⟨Tarn.wsub 6 i, Tarn.Tx.Link.sub_lt 6 i⟩ : Tarn.U256).val
  else tarn_do return i

def choosePath : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    if (2 + 3 : Nat) == 5 then
      if (3 * 4 : Nat) == 13 then
        return [57005]
      else
        let mut total := 0
        for i in [0:(loadWord 0 % 5)] do
          if i == 3 then
            -- Only this branch knows that the argument is one.
            let v ← weight (4 - i)
            total := total + v
          else
            let z ← dependent i
            total := total + z
        if loadWord 0 == 0 then
          return [17]
        else
          return [23 + total]
    else
      return [48879]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM choosePath)
plain_kernel dispatch
