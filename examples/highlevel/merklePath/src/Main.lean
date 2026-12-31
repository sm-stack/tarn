import Tarn
open Tarn.Surface

def hashPair [ChainCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then Tarn.hashTwo b a else Tarn.hashTwo a b

def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root

open Tarn.Tx

def MerklePath.verify (proof : CallArray Bytes32) (root leaf : Bytes32) : Tx Bool := do
  let mut node := leaf
  for i in [0:proof.len] do
    let x ← proof.item i
    let h ← if x.val < node.val then hashBytes (Tarn.wordsBytes [x.val, node.val])
            else hashBytes (Tarn.wordsBytes [node.val, x.val])
    node := Tarn.Word256.ofNat h
  return node == root

contract TypedVerify [MerklePath.verify]
