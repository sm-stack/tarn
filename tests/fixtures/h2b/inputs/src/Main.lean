import Adder.Precompiles
open Adder.Surface

@[plain_fn] def first (xs : Array U256) : U256 := xs[0]!
@[external] def readFirst (xs : Array U256) : U256 := first xs
