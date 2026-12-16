import Adder.Prelude
open Adder.Surface

set_option adder.unroll 4

def hashPair [CallCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then Adder.hashTwo b a else Adder.hashTwo a b

@[external]
def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root
