import Tarn
open Tarn.Surface

def run [CallCtx] (input : CallBytes) : May Bytes32 :=
  identityWord input

contract [run "run(bytes)(bytes32)"]
