import Adder.Export
import Exp64.Pow

/-- `lake env lean --run Export.lean pow` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["pow"] => Adder.exportGraph Exp64.powChecked.kernel
  | _ => IO.eprintln "usage: pow"; return 1
  return 0
