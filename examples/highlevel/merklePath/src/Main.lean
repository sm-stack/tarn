import Tarn
open Tarn.Surface

def hashPair [ChainCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then Tarn.hashTwo b a else Tarn.hashTwo a b

def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root

def MerklePath.step [CallCtx] (state : Bytes32 × Nat) : Bytes32 × Nat :=
  let x : Bytes32 := Tarn.Word256.read Tarn.currentCall state.2
  (hashPair state.1 x, Tarn.wadd state.2 32)

-- Process four siblings at a time, then finish the remaining zero to three.
def MerklePath.verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Pure Bool := tarn_do
  let mut s := (leaf, proof.off)
  for _ in [0:Tarn.wshr 2 proof.len] do
    s := step s
    s := step s
    s := step s
    s := step s
  for _ in [0:Tarn.wand proof.len 3] do
    s := step s
  return s.1 == root

contract TypedVerify [MerklePath.verify]
