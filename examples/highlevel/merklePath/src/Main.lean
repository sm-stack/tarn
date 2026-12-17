import Adder.Prelude
open Adder.Surface
set_option adder.coreOnly true

def hashPair [ChainCtx] (a b : Bytes32) : Bytes32 :=
  if b < a then Adder.hashTwo b a else Adder.hashTwo a b

def verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : Bool :=
  proof.foldl leaf hashPair == root

def MerklePath.step [CallCtx] (state : Bytes32 × Nat) : Bytes32 × Nat :=
  let x : Bytes32 := Adder.Word256.read Adder.currentCall state.2
  (hashPair state.1 x, Adder.wadd state.2 32)

-- Process four siblings at a time, then finish the remaining zero to three.
@[external]
def MerklePath.verify [CallCtx] (proof : CallArray Bytes32) (root leaf : Bytes32) : View Bool :=
  Adder.Core.seq (m := View) (Adder.Core.forLoop (Adder.wshr 2 proof.len) (leaf, proof.off) fun _ s =>
    let s := step s
    let s := step s
    let s := step s
    Adder.Core.ret (.cont (step s))) fun start =>
  Adder.Core.seq (m := View) (Adder.Core.forLoop (Adder.wand proof.len 3) start fun _ s =>
    Adder.Core.ret (.cont (step s))) fun result =>
  Adder.Core.ret (result.1 == root)
