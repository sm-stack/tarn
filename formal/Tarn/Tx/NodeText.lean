/- Scalar graph records consumed by the ordered optimizer. -/
import Tarn.Kernel
import Tarn.Surface.SurfaceAbi

namespace Tarn

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The name of an instruction in the graph text. -/
def opName : Op → String
  | .add => "wadd" | .mul => "wmul" | .sub => "wsub" | .div => "wdiv" | .sdiv => "sdiv"
  | .mod => "wmod" | .smod => "smod" | .addmod => "waddmod" | .mulmod => "wmulmod" | .exp => "wexp"
  | .lt => "S" | .slt => "slt" | .eq => "E" | .iszero => "Z" | .and => "D" | .or => "or"
  | .xor => "xor" | .not => "not" | .clz => "clz" | .shl => "shlby" | .shr => "shrby" | .sar => "sar" | .byte => "byte"

def exportKernelNode : Kernel.Node → Except String String
  | .input off => pure s!"I {off}"
  | .const c => pure s!"C {hexDigits c}"
  | .add x y => pure s!"A {x} {y}"
  | .mul x y => pure s!"M {x} {y}"
  | .var j => pure s!"V {j}"
  | .ite c x y => pure s!"T {c} {x} {y}"
  | .neg x => pure s!"G {x}"
  | .word off => pure s!"W {off}"
  | .read x => pure s!"read {x}"
  | .size => pure "size"
  | .value => pure "value"
  | .keccak args => pure s!"keccak {" ".intercalate (args.map toString)}"
  | .hash args cuts =>
    pure s!"hash {" ".intercalate ((args.zip cuts).map fun (x, start, len) => s!"{x}:{start}:{len}")}"
  | .num c => pure s!"U {hexDigits c}"
  | .ofWord x => pure s!"F {x}"
  | .op o args => pure s!"{opName o} {" ".intercalate (args.map toString)}"
  | .pick table mask j => pure s!"K {mask} {j} {" ".intercalate (table.map hexDigits)}"
  | .loop b count init [] (.res j) => pure s!"L {b} {count} {j} {" ".intercalate (init.map toString)}"
  | .wvar j => pure s!"WV {j}"
  | .loop b count init [] (.word j) => pure s!"WL {b} {count} {j} {" ".intercalate (init.map toString)}"
  | .call f args [] (.res j) => pure s!"call {f} {j} {" ".intercalate (args.map toString)}"
  | .call f args [] (.word j) => pure s!"wcall {f} {j} {" ".intercalate (args.map toString)}"
  | _ => throw "the graph text has no line for a node over arrays"

def Precompile.addr : Precompile → Nat
  | .ecRecover => 1
  | .sha256 => 2
  | .ripemd160 => 3
  | .identity => 4
  | .modexp => 5
  | .bn254Add => 6
  | .bn254Mul => 7
  | .bn254Pairing => 8
  | .blake2f => 9
  | .kzgPointEval => 10
  | .bls12G1Add => 11
  | .bls12G1Msm => 12
  | .bls12G2Add => 13
  | .bls12G2Msm => 14
  | .bls12Pairing => 15
  | .bls12MapFpToG1 => 16
  | .bls12MapFp2ToG2 => 17
  | .p256Verify => 0x100

/-- A kernel as the text has it: each body's lines, what it asks, the
    node that stops it and its next state; the kernel's own lines, its
    outputs, what it requires, each entry as the text has it. -/
structure Graph where
  modulus : Nat
  bodies : List (List String × List String × Option Nat × List Nat)
  nodes : List String
  outs : List Nat
  requires : List String

def Graph.print (c : Graph) : IO Unit := do
  if c.modulus == 0 then
    throw (IO.userError "the kernel's modulus is 0: `modulo` comes before any node, and names a number above 0")
  if c.modulus != P then
    IO.println s!"P {hexDigits c.modulus}"
  -- Each loop body first: `B`, its nodes, what it asks (`Q`), the node
  -- that stops it (`stop`), then `N` and its next-state nodes.
  for (lines, asks, stop, next) in c.bodies do
    IO.println "B"
    for line in lines do
      IO.println line
    if !asks.isEmpty then
      IO.println ("Q " ++ " ".intercalate asks)
    if let some s := stop then
      IO.println s!"stop {s}"
    IO.println ("N " ++ " ".intercalate (next.map toString))
  for line in c.nodes do
    IO.println line
  IO.println ("O " ++ " ".intercalate (c.outs.map toString))
  if !c.requires.isEmpty then
    IO.println ("Q " ++ " ".intercalate c.requires)

class Exports (α : Type) where
  graph : α → Except String Graph

/-- Print a kernel for the optimizer. -/
def exportGraph {α : Type} [Exports α] (k : α) : IO Unit :=
  match Exports.graph k with
  | .ok g => g.print
  | .error why => throw (IO.userError why)

end Tarn
