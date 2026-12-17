import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(uint256,uint256)"]
def run [CallCtx] (a b c d e f g h : U256) : May G1 :=
  modexpLimbs #[a, b, c, d, e, f, g, h]
