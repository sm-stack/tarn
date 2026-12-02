/-
Text form of a kernel, read by the optimizer: its loop bodies, then one node
per line in position order, then the output positions, then the positions of
the nodes it requires to be nonzero, if it requires any.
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
  | .ite c x y => s!"T {c} {x} {y}"
  | .neg x => s!"G {x}"
  | .word off => s!"W {off}"
  | .num c => s!"U {hexDigits c}"
  | .ofWord x => s!"F {x}"
  | .shr k x => s!"R {k} {x}"
  | .eq x y => s!"E {x} {y}"
  | .lt x y => s!"S {x} {y}"
  | .isZero x => s!"Z {x}"
  | .and x y => s!"D {x} {y}"
  | .loop b count init j => s!"L {b} {count} {j} {" ".intercalate (init.map toString)}"

/-- Print a kernel for the optimizer. -/
def exportGraph (k : K (List V)) : IO Unit := do
  let c := compile k
  -- Each loop body first: `B`, its nodes, then `N` and its next-state nodes.
  for body in c.bodies do
    IO.println "B"
    for n in body.nodes do
      IO.println (exportNode n)
    IO.println ("N " ++ " ".intercalate (body.next.map toString))
  for n in c.nodes do
    IO.println (exportNode n)
  IO.println ("O " ++ " ".intercalate (c.outs.map toString))
  if !c.requires.isEmpty then
    IO.println ("Q " ++ " ".intercalate (c.requires.map toString))

end Adder
