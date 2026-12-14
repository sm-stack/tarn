import Adder.Precompiles
open Adder.Surface

@[abi "run(bytes)(bytes32)"]
def run [CallCtx] (input : BytesSlice) : May Bytes32 :=
  identityWord input
