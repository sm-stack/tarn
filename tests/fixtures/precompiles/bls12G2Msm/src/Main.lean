import Tarn
open Tarn.Surface

def run [CallCtx] (a b c d e f g h i : U256) : May BlsG2 :=
  bls12G2MSM #[a, b, c, d, e, f, g, h, i]

contract [run "run(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)"]
