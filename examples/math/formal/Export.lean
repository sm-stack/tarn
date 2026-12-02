import Adder.Export
import Math.MulDiv
import Math.Words
import Math.Log2
import Math.Ints
import Math.Checked

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["muldiv"] => Adder.exportGraph Math.mulDiv
  | ["words"] => Adder.exportGraph Math.words
  | ["log2"] => Adder.exportGraph Math.log2
  | ["ints"] => Adder.exportGraph Math.ints
  | ["checked"] => Adder.exportGraph Math.checked
  | _ =>
    IO.eprintln "usage: <kernel>, one of: muldiv, words, log2, ints, checked"
    return 1
  return 0
