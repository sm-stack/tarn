import Tarn
open Tarn.Surface

def groth16 [CallCtx] (pairs : CallBytes) : May Bool := kernel_do
  require! pairs.len == 768
  bn254Pairing pairs

contract [groth16 "groth16(bytes)(bool)"]
