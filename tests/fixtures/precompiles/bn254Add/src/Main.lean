import Tarn
open Tarn.Surface

def run [CallCtx] (a b c d : U256) : May G1 :=
  bn254Add (a, b) (c, d)

contract [run "run(uint256,uint256,uint256,uint256)(uint256,uint256)"]
