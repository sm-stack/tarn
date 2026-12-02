import Adder.Gen
import Control.Pick

/-- `lake env lean --run Gen.lean <kernel> <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pick" :: rest => Adder.Gen.main Control.pick "Control.pick" ["Control.Pick"] rest
  | _ => do
    IO.eprintln "usage: <kernel> ..., with <kernel> one of: pick"
    return 1
