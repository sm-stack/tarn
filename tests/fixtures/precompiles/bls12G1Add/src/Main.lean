import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(uint256,uint256,uint256,uint256)"]
def run [CallCtx] (a b c d e f g h : U256) : May BlsG1 :=
  bls12G1Add ((a, b), (c, d)) ((e, f), (g, h))
