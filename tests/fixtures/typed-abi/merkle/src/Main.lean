import Tarn
open Tarn

namespace TypedAbi
variable [CallCtx]

def hashPair (a b : Bytes32) : Bytes32 :=
  if b < a then hashTwo b a else hashTwo a b

def verify (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root
end TypedAbi

open Tarn.Tx

def verifyPath (proof : CallArray Bytes32) (root leaf : Bytes32) : Tx Bool := do
  let mut node := leaf
  for i in [0:proof.len] do
    let x ← proof.item i
    let h ← if x.val < node.val then hashBytes (wordsBytes [x.val, node.val])
            else hashBytes (wordsBytes [node.val, x.val])
    node := Word256.ofNat h
  return node == root

contract MerkleTable [verifyPath "verify(bytes32[],bytes32,bytes32)(bool)"]
