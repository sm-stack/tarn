import Adder.Gen
import Control.Pick
import Control.Pow

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pick" :: rest => Adder.Gen.main Control.pick "Control.pick" ["Control.Pick"] rest
  | "pow" :: rest => Adder.Gen.main Control.pow "Control.pow" ["Control.Pow"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: pick, pow"
    return 1
