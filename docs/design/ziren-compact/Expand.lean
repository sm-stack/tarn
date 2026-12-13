import Lanes
open Adder Adder.Prelude E4 Lanes

@[plain_fn] def coefficient (cd : Call) (pos : Word) := spread (E4.read cd pos)

def verifyExpand (cd : Call) : May (List Nat) := do
  require! weq (dataSize cd) 128
  return [coefficient cd 0,coefficient cd 16,coefficient cd 32,coefficient cd 48,
          coefficient cd 64,coefficient cd 80,coefficient cd 96,coefficient cd 112]
