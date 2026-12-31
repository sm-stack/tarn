import Tarn
open Tarn hiding dispatch
open Tarn.Tx

structure Totals where
  sum : Nat
  product : Nat

def pair (a b : U256) : Tx (List Nat) := pure [a.val, b.val]

def totals (a b : U256) : Tx (List Nat) :=
  let t : Totals := ⟨wadd a.val b.val, wmul a.val b.val⟩
  pure [t.sum, t.product]

contract dispatch [pair "pair(uint256,uint256)(uint256,uint256)",
  totals "totals(uint256,uint256)(uint256,uint256)"]
