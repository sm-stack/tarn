import Adder.Precompiles
open Adder.Surface

@[abi "groth16(bytes)(bool)"]
def groth16 [CallCtx] (pairs : BytesSlice) : May Bool := kernel_do
  require! pairs.len == 768
  bn254Pairing pairs
