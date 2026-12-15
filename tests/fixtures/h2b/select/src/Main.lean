import Adder.Precompiles
open Adder.Surface

@[external] def selectDigest [CallCtx] (x y : U256) (b : Bool) : May Bytes32 := do
  let xs := if b then Array.replicate 2 x else Array.replicate 2 y
  sha256Words xs
