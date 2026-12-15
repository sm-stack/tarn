import Adder.Precompiles
open Adder.Surface

@[external] def digest [CallCtx] (x y : U256) : May Bytes32 := do
  let mut xs := Array.replicate 2 x
  for i in [:2] do
    xs := xs.set! i y
  sha256Words xs
