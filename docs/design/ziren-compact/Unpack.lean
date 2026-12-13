import Extension
open Adder Adder.Prelude E4

-- Restore checked PCS challenges to the register representation.
def verifyUnpack (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 128
  return [E4.read cd 0,E4.read cd 16,E4.read cd 32,E4.read cd 48,
          E4.read cd 64,E4.read cd 80,E4.read cd 96,E4.read cd 112]
