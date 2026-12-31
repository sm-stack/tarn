import Tarn
open Tarn.Surface

def run [CallCtx] (input : CallBytes) : May G1 :=
  kzgPointEval input

contract [run "run(bytes)(uint256,uint256)"]
