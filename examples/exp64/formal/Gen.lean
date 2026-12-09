import Adder.Gen
import Exp64.Pow

/-- `lake env lean --run Gen.lean pow <generator arguments>`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "pow" :: rest => Adder.Gen.main Exp64.powChecked.kernel "Exp64.powChecked.kernel" ["Exp64.Pow"] rest
  | _ => do IO.eprintln "usage: pow ..."; return 1
