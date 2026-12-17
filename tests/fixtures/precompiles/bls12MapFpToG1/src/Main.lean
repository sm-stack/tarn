import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256)(uint256,uint256,uint256,uint256)"]
def run [CallCtx] (a b : U256) : May BlsG1 :=
  bls12MapFpToG1 (a, b)
