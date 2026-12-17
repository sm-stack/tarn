import Adder.Prelude
import Adder.Surface.Table
open Adder.Surface
set_option adder.coreOnly true

-- First half of the powers of the primitive 512th root 11^24 mod 12289.
table! twiddles : Array Nat :=
  (Array.range 256).map fun i => (11^24 % 12289)^i % 12289

-- Both indices are checked by products before either lookup.
private def product (i x : Nat) : View Nat := adder_do
  unchecked do
    return Adder.wmulmod x twiddles[i] 12289

-- The ROM comparison also sends arbitrary four-byte prefixes.
def products (i x j y : Nat) : View (Nat × Nat) := adder_do
  require! i < 256
  require! j < 256
  return (← product i x, ← product j y)
