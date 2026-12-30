import Tarn
open Tarn.Surface

def shaPair [CallCtx] (x y : U256) : May Bytes32 := kernel_do
  sha256Words #[x,y]

contract [shaPair "shaPair(uint256,uint256)(bytes32)"]
