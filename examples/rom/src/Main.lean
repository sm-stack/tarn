import Adder.Surface.SurfaceAbi
import Adder.Surface.Table
open Adder.Surface

-- First half of the powers of the primitive 512th root 11^24 mod 12289.
table! twiddles : Array Nat :=
  (Array.range 256).map fun i => (11^24 % 12289)^i % 12289

-- The ROM comparison also sends arbitrary four-byte prefixes.
def products (i x j y : Nat) : View (Nat × Nat) := do
  require! i < 256
  require! j < 256
  return (mulmod x twiddles[i]! 12289, mulmod y twiddles[j]! 12289)
