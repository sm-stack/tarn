import Tarn
open Tarn.Surface

def run [CallCtx] (a b : U256) : May BlsG1 :=
  bls12MapFpToG1 (a, b)

contract [run "run(uint256,uint256)(uint256,uint256,uint256,uint256)"]
