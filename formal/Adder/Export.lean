/-
Text form of a kernel, read by the optimizer: its loop bodies, then one node
per line in position order, then the output positions, then the positions of
the nodes it requires to be nonzero, if it requires any, each followed by a
colon and the bytes it reverts with if it has some. A kernel whose modulus
is not the default's starts with a line that names it. A contract is its
functions one after another, each under a line with its selector.
-/
import Adder.Build

namespace Adder

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The name of an instruction in the graph text. -/
def opName : Op → String
  | .add => "wadd" | .mul => "wmul" | .sub => "wsub" | .div => "wdiv" | .sdiv => "sdiv"
  | .mod => "wmod" | .smod => "smod" | .addmod => "waddmod" | .mulmod => "wmulmod" | .exp => "wexp"
  | .lt => "S" | .slt => "slt" | .eq => "E" | .iszero => "Z" | .and => "D" | .or => "or"
  | .xor => "xor" | .not => "not" | .shl => "shlby" | .shr => "shrby" | .sar => "sar" | .byte => "byte"

def exportNode : Node → String
  | .input off => s!"I {off}"
  | .const c => s!"C {hexDigits c}"
  | .add x y => s!"A {x} {y}"
  | .mul x y => s!"M {x} {y}"
  | .var j => s!"V {j}"
  | .ite c x y => s!"T {c} {x} {y}"
  | .neg x => s!"G {x}"
  | .word off => s!"W {off}"
  | .read x => s!"read {x}"
  | .size => "size"
  | .value => "value"
  | .keccak args => s!"keccak {" ".intercalate (args.map toString)}"
  | .hash args cuts =>
    s!"hash {" ".intercalate ((args.zip cuts).map fun (x, start, len) => s!"{x}:{start}:{len}")}"
  | .num c => s!"U {hexDigits c}"
  | .ofWord x => s!"F {x}"
  | .op o args => s!"{opName o} {" ".intercalate (args.map toString)}"
  | .pick table mask j => s!"K {mask} {j} {" ".intercalate (table.map hexDigits)}"
  | .loop b count init j => s!"L {b} {count} {j} {" ".intercalate (init.map toString)}"
  | .wvar j => s!"WV {j}"
  | .wloop b count init j => s!"WL {b} {count} {j} {" ".intercalate (init.map toString)}"
  | .call f args j => s!"call {f} {j} {" ".intercalate (args.map toString)}"
  | .wcall f args j => s!"wcall {f} {j} {" ".intercalate (args.map toString)}"

/-- Print a kernel for the optimizer. -/
def exportGraph (k : K (List V)) : IO Unit := do
  let c := compile k
  if c.modulus == 0 then
    throw (IO.userError "the kernel's modulus is 0: `modulo` comes before any node, and names a number above 0")
  if c.modulus != Compiled.empty.modulus then
    IO.println s!"P {hexDigits c.modulus}"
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
