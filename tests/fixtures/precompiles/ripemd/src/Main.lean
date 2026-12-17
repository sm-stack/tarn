import Adder.Precompiles
open Adder.Surface

@[external "ripemd(bytes)(uint256)"]
def ripemd [CallCtx] (input : BytesSlice) : May U256 := ripemd160 input
