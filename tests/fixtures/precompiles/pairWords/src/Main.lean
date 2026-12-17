import Adder.Precompiles
open Adder.Surface

@[external "run(uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256,uint256)(bool)"]
def run [CallCtx] (a b c d e f g h i j k l m n o p q r s t u v w x : U256) : May Bool :=
  bn254PairingWords #[a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x]
