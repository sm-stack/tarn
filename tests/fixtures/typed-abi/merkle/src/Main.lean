import Tarn
open Tarn

set_option tarn.unroll 4
namespace TypedAbi
variable [CallCtx]

def hashPair (a b : Bytes32) : Bytes32 :=
  if b < a then hashTwo b a else hashTwo a b

def verify (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root
end TypedAbi

contract [TypedAbi.verify "verify(bytes32[],bytes32,bytes32)(bool)"]
