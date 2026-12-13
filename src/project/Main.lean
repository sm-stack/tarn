import Adder.Prelude

open Adder.Prelude

-- add(uint256,uint256)
def add (cd : Call) : May (List Word) := do
  require! matchSelector cd 0x771602f7 2
  return [arg0 cd + arg1 cd]
