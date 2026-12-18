import Tarn.Precompiles
open Tarn.Surface

@[external "groth16(bytes)(bool)"]
def groth16 [CallCtx] (pairs : BytesSlice) : May Bool := kernel_do
  require! pairs.len == 768
  bn254Pairing pairs
