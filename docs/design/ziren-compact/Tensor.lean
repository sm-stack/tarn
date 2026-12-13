import Extension
open Adder Adder.Prelude E4

-- Scale a contiguous eight-element slice of the low tensor.
def verifyTensor (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 288
  let x := cd 0
  return [mul x (cd 32),mul x (cd 64),mul x (cd 96),mul x (cd 128),
          mul x (cd 160),mul x (cd 192),mul x (cd 224),mul x (cd 256)]
