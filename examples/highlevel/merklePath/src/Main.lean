import Adder.Prelude
open Adder

set_option adder.unroll 4

def hashPair [CallCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then hashTwo b a else hashTwo a b

@[abi "verify(bytes32[],bytes32,bytes32)(bool)"]
def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root
