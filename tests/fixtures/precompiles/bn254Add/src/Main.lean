import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256,uint256)(uint256,uint256)"]
def run [CallCtx] (a b c d : U256) : May G1 :=
  bn254Add (a, b) (c, d)
