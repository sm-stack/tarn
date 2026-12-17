import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)"]
def run [CallCtx] (a b c d e f g h i : U256) : May BlsG2 :=
  bls12G2MSM #[a, b, c, d, e, f, g, h, i]
