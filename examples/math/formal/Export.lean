import Adder.Export
import Math.MulDiv
import Math.Words

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["muldiv"] => Adder.exportGraph Math.mulDiv
  | ["words"] => Adder.exportGraph Math.words
  | _ =>
    IO.eprintln "usage: <kernel>, one of: muldiv, words"
    return 1
  return 0
