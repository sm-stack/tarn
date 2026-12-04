import Adder.Export
import Math.MulDiv
import Math.Words
import Math.Log2
import Math.Ints
import Math.Checked
import Math.MulDivPlain
import Math.Gf128

/-- `lake env lean --run Export.lean <kernel>` prints that kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["muldiv"] => Adder.exportGraph Math.mulDiv
  | ["muldiv-plain"] => Adder.exportGraph Math.mulDivPlain.kernel
  | ["words"] => Adder.exportGraph Math.words
  | ["log2"] => Adder.exportGraph Math.log2
  | ["ints"] => Adder.exportGraph Math.ints
  | ["checked"] => Adder.exportGraph Math.checked
  | ["gf128"] => Adder.exportGraph Math.gf128Mul.kernel
  | ["gf128-bits"] => Adder.exportGraph Math.gf128MulBits.kernel
  | _ =>
    IO.eprintln "usage: <kernel>, one of: muldiv, words, log2, ints, checked, muldiv-plain, gf128, gf128-bits"
    return 1
  return 0
