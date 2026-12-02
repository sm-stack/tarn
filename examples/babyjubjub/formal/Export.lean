import Adder.Export
import BabyJubJub.Source

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["key"] => Adder.exportGraph BabyJubJub.isValidPublicKey
  | ["key-early"] => Adder.exportGraph BabyJubJub.isValidPublicKeyEarly
  | ["key-require"] => Adder.exportGraph BabyJubJub.requireValidPublicKey
  | ["contract"] => Adder.exportContract BabyJubJub.contract
  | _ =>
    IO.eprintln "usage: <kernel>, one of: key, key-early, key-require, contract"
    return 1
  return 0
