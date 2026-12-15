import Adder.Precompiles
open Adder.Surface

@[abi "blsPairing(bytes)(bool)"]
def blsPairing [CallCtx] (pairs : BytesSlice) : May Bool := bls12Pairing pairs
