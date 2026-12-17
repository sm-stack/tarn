import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256)(uint256,uint256)"]
def run [CallCtx] (a b c : U256) : May G1 :=
  bn254Mul (a, b) c
