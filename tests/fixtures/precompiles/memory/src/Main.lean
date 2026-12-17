import Adder.Precompiles
open Adder.Surface

@[external "shaPair(uint256,uint256)(bytes32)"]
def shaPair [CallCtx] (x y : U256) : May Bytes32 := kernel_do
  sha256Words #[x,y]
