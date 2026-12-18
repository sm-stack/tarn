import Tarn.Precompiles
open Tarn.Surface

@[external "run(bytes)(uint256,uint256)"]
def run [CallCtx] (input : BytesSlice) : May G1 :=
  kzgPointEval input
