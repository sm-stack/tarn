import Tarn

open Tarn.Surface
open scoped Tarn.Surface.WordOps

def choosePath : Pure (List Nat) := Pure.withCall <| tarn_do
  unchecked do
    if (2 + 3 : Nat) == 5 then
      if (3 * 4 : Nat) == 13 then
        return [57005]
      else
        if loadWord 0 == 0 then
          return [17]
        else
          return [23]
    else
      return [48879]

def dispatch : Tx (List Nat) := Tarn.Tx.View.toTx (liftM choosePath)
plain_kernel dispatch
