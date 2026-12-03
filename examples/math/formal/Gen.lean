import Adder.Gen
import Math.MulDiv
import Math.Words
import Math.Log2
import Math.Ints
import Math.Checked
import Math.MulDivPlain

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "muldiv" :: rest => Adder.Gen.main Math.mulDiv "Math.mulDiv" ["Math.MulDiv"] rest
  | "words" :: rest => Adder.Gen.main Math.words "Math.words" ["Math.Words"] rest
  | "log2" :: rest => Adder.Gen.main Math.log2 "Math.log2" ["Math.Log2"] rest
  | "ints" :: rest => Adder.Gen.main Math.ints "Math.ints" ["Math.Ints"] rest
  | "checked" :: rest => Adder.Gen.main Math.checked "Math.checked" ["Math.Checked"] rest
  | "muldiv-plain" :: rest =>
    Adder.Gen.main Math.mulDivUnchecked.kernel "Math.mulDivUnchecked.kernel" ["Math.MulDivPlain"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: muldiv, words, log2, ints, checked, muldiv-plain"
    return 1
