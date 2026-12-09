import Adder.Export
import Do.Pow
import Do.Sum

/-- `lake env lean --run Export.lean <kernel>` prints the kernel's graph. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["pow"] => Adder.exportGraph Do.powChecked.kernel
  | ["sum-checked"] => Adder.exportGraph Do.sumChecked.kernel
  | ["sum-checked-by4"] => Adder.exportGraph Do.sumChecked.by4.kernel
  | _ => IO.eprintln "usage: pow | sum-checked | sum-checked-by4"; return 1
  return 0
