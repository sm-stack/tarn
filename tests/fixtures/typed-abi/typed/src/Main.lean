import Tarn
open Tarn hiding dispatch
open Tarn.Tx

error! InvalidProof

def increment (x : U256) : Tx U256 := do
  Core.req (decide (x.val ≠ 0)) InvalidProof
  return Word256.ofNat (wadd x.val 1)

def equal (x y : Bytes32) : Surface.Pure Bool := pure (x == y)
def recipient (a : Address) : Surface.Pure Address := pure a

def combine (a b : U256) : Tx U256 := do
  Core.req (decide (a.val < 97) && decide (b.val < 97)) []
  return Word256.ofNat (wmod (wsub (wadd (wadd (wmul a.val b.val) a.val) 97) b.val) 97)

contract dispatch [increment, equal, recipient, combine]
