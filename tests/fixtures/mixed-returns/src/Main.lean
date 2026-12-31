import Tarn

open Tarn Tarn.Tx

def next (x : U256) : Surface.Pure U256 := pure (Word256.ofNat (wadd x.val 1))

def pair (x y : U256) : Tx (List Nat) := pure [wadd x.val y.val, wmul x.val y.val]

def ping : Tx Unit := pure ()

def equal (a b : Bytes32) : Surface.Pure Bool := pure (a == b)

def words (xs : CallArray U256) : Tx (List Nat) := do
  let mut out : List Nat := []
  for i in [0:xs.len] do
    let x ← xs.item i
    out := out ++ [x.val]
  returnBytes (encoded [.ofWords out])

def echo (data : CallBytes) : Tx (List Nat) := do
  returnBytes (encoded [.ofBytes (← data.bytes)])

contract Mixed [next, pair "pair(uint256,uint256)(uint256,uint256)", ping, equal,
  words "words(uint256[])(uint256[])", echo "echo(bytes)(bytes)"]
