import Adder.Prelude
open Adder.Surface

set_option adder.unroll 4

def hashPair [ChainCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then Adder.hashTwo b a else Adder.hashTwo a b

def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root

@[external]
def MerklePath.verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : View Bool := do
  return _root_.verify proof root leaf
