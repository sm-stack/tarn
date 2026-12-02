/-
Text form of a kernel, read by the optimizer: one node per line in position
order, then the output positions.
-/
import Adder.Build

namespace Adder

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def exportNode : Node → String
  | .input off => s!"I {off}"
  | .const c => s!"C {hexDigits c}"
  | .add x y => s!"A {x} {y}"
  | .mul x y => s!"M {x} {y}"
  | .var j => s!"V {j}"

/-- Print a kernel for the optimizer. -/
def exportGraph (k : K (List V)) : IO Unit := do
  let (nodes, outs) := compile k
  for n in nodes do
    IO.println (exportNode n)
  IO.println ("O " ++ " ".intercalate (outs.map toString))

end Adder
