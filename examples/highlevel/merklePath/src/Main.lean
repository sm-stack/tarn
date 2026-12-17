import Adder.Prelude
open Adder.Surface
set_option adder.coreOnly true

@[adder_pure] def hashPair [ChainCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then Adder.hashTwo b a else Adder.hashTwo a b

def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root

@[adder_pure] def MerklePath.step [CallCtx] (state : Bytes32 × Nat) : Bytes32 × Nat :=
  let x : Bytes32 := Adder.Word256.read Adder.currentCall state.2
  (hashPair state.1 x, Adder.wadd state.2 32)

-- Process four siblings at a time, then finish the remaining zero to three.
@[external]
def MerklePath.verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : View Bool := adder_do
  let mut s := (leaf, proof.off)
  for _ in [0:Adder.wshr 2 proof.len] do
    s := step s
    s := step s
    s := step s
    s := step s
  for _ in [0:Adder.wand proof.len 3] do
    s := step s
  return s.1 == root
