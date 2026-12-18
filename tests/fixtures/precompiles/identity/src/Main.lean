import Tarn.Precompiles
open Tarn.Surface

@[external "run(bytes)(bytes32)"]
def run [CallCtx] (input : BytesSlice) : May Bytes32 :=
  identityWord input
