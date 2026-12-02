/-
Text form of a kernel, read by the optimizer: its loop bodies, then one node
per line in position order, then the output positions, then the positions of
the nodes it requires to be nonzero, if it requires any, each followed by a
colon and the bytes it reverts with if it has some. A contract is its
functions one after another, each under a line with its selector.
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
  | .wadd x y => s!"wadd {x} {y}"
  | .wsub x y => s!"wsub {x} {y}"
  | .wmul x y => s!"wmul {x} {y}"
  | .wdiv x y => s!"wdiv {x} {y}"
  | .wmod x y => s!"wmod {x} {y}"
  | .or x y => s!"or {x} {y}"
  | .xor x y => s!"xor {x} {y}"
  | .not x => s!"not {x}"
  | .shl k x => s!"shl {k} {x}"
  | .waddmod x y n => s!"waddmod {x} {y} {n}"
  | .wmulmod x y n => s!"wmulmod {x} {y} {n}"
  | .shlBy x y => s!"shlby {x} {y}"
  | .shrBy x y => s!"shrby {x} {y}"
  | .sar x y => s!"sar {x} {y}"
  | .sdiv x y => s!"sdiv {x} {y}"
  | .smod x y => s!"smod {x} {y}"
  | .slt x y => s!"slt {x} {y}"
  | .wexp x y => s!"wexp {x} {y}"
  | .pick table mask j => s!"K {mask} {j} {" ".intercalate (table.map hexDigits)}"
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
    let byte (b : Nat) : String := String.ofList ((Nat.toDigits 16 (b / 16)) ++ (Nat.toDigits 16 (b % 16)))
    let one : Nat × List Nat → String
      | (r, []) => toString r
      | (r, data) => s!"{r}:{"".intercalate (data.map byte)}"
    IO.println ("Q " ++ " ".intercalate (c.requires.map one))

/-- Print a contract for the optimizer: each function's selector on an `X`
    line, then the function as `exportGraph` prints it. -/
def exportContract (fs : Contract) : IO Unit := do
  for (sel, k) in fs do
    IO.println s!"X {hexDigits sel}"
    exportGraph k

end Adder
