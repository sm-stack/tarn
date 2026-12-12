import Adder.Export
import Arr.Slices

def main (args : List String) : IO Unit := do
  match args with
  | ["digest"] => Adder.exportArrays Arr.digest.kernel
  | ["tagged"] => Adder.exportArrays Arr.tagged.kernel
  | _ => throw (IO.userError "expected digest or tagged")
