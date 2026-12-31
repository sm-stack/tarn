import Tarn
open Tarn hiding dispatch
open Tarn.Tx

def next (x : U256) : Tx (List Nat) := do
  if x.val < 5 then return [1, wadd x.val 1]
  return [0, 0]

contract dispatch [next "next(uint256)(bool,uint256)"]
