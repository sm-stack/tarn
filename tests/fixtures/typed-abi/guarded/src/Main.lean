import Tarn
open Tarn hiding dispatch
open Tarn.Tx

def reduce97 (x : Nat) := wmod x 97

theorem canonical_eq (x : Nat) (h : x < 97) : reduce97 x = x :=
  Nat.mod_eq_of_lt h

def target (x : U256) : Tx U256 := do
  Core.req (decide (x.val < 97)) []
  return Word256.ofNat (reduce97 x.val)

contract dispatch [target]
