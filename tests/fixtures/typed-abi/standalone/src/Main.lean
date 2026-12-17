import Adder.Prelude
open scoped Adder.Surface.Unchecked
open Adder

-- Standalone entries have the same fixed layout as typed ABI results.
def next (x : U256) : May (Option U256) := kernel_do
  if x < 5 then return some (x + 1)
  return none
