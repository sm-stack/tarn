import Adder.Precompiles
open Adder.Surface

@[external "run(bytes)(uint256,uint256)"]
def run [CallCtx] (input : BytesSlice) : May G1 :=
  kzgPointEval input
