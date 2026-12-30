import Tarn
open Tarn.Surface

def ripemd [CallCtx] (input : CallBytes) : May U256 := ripemd160 input

contract [ripemd "ripemd(bytes)(uint256)"]
