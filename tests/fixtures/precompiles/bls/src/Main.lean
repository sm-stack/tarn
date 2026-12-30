import Tarn
open Tarn.Surface

def blsPairing [CallCtx] (pairs : CallBytes) : May Bool := bls12Pairing pairs

contract [blsPairing "blsPairing(bytes)(bool)"]
