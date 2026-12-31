import Tarn
open Tarn.Surface

def run [CallCtx] (a b c : U256) : May G1 :=
  bn254Mul (a, b) c

contract [run "run(uint256,uint256,uint256)(uint256,uint256)"]
