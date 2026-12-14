import Adder.Prelude
open Adder.Prelude Adder

def hashPair (cd : Call) (a b : Word) : Word :=
  if b < a then keccak cd [b, a] else keccak cd [a, b]

set_option adder.unroll 4
@[abi "verify(bytes32[],bytes32,bytes32)(bool)"]
def verify (cd : Call) (proof : ArraySlice) (root leaf : Word) : Word :=
  proof.foldl cd leaf (hashPair cd) == root
