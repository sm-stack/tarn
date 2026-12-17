import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256,uint256)(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)"]
def run [CallCtx] (a b c d : U256) : May BlsG2 :=
  bls12MapFp2ToG2 ((a, b), (c, d))
