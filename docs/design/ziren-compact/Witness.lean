import Adder.Prelude
open Adder Adder.Prelude

-- A commitment or an OOD evaluation resets the word cursor. An
-- evaluation with a query witness consumes the first word immediately.
def verifyWitness (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 96
  let n := cd 32
  require! weq n 16 ||| weq n 20 ||| weq n 32
  let h := if weq n 16 != 0 then keccakOf cd [(cd 0,0,32),(cd 64,0,16)] else if weq n 20 != 0 then keccakOf cd [(cd 0,0,32),(cd 64,0,20)] else keccakOf cd [(cd 0,0,32),(cd 64,0,32)]
  require! wiszero (weq n 20 &&& wiszero (wiszero (h &&& (0xffffff07 <<< 224))))
  return [h,8-weq n 20]
