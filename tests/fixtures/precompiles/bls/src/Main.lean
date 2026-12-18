import Tarn.Precompiles
open Tarn.Surface

@[external "blsPairing(bytes)(bool)"]
def blsPairing [CallCtx] (pairs : BytesSlice) : May Bool := bls12Pairing pairs
