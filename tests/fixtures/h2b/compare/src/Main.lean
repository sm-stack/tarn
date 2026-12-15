import Adder.Precompiles
open Adder.Surface

@[external] def ordered (a b : U256) : May U256 := do
  require! a.val ≠ b.val
  require! a.val < b.val
  require! a.val ≤ b.val
  return a
