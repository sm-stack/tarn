/-
Text form of a kernel, read by the optimizer: its loop bodies, then one node
per line in position order, then the output positions, then the positions of
the nodes it requires to be nonzero, if it requires any, each followed by a
colon and the bytes it reverts with if it has some. A kernel whose modulus
is not the default's starts with a line that names it. A contract is its
functions one after another, each under a line with its selector.
-/
import Adder.Proof.Build
import Adder.Kernel
import Adder.Surface.SurfaceAbi

namespace Adder

def hexDigits (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The name of an instruction in the graph text. -/
def opName : Op → String
  | .add => "wadd" | .mul => "wmul" | .sub => "wsub" | .div => "wdiv" | .sdiv => "sdiv"
  | .mod => "wmod" | .smod => "smod" | .addmod => "waddmod" | .mulmod => "wmulmod" | .exp => "wexp"
  | .lt => "S" | .slt => "slt" | .eq => "E" | .iszero => "Z" | .and => "D" | .or => "or"
  | .xor => "xor" | .not => "not" | .clz => "clz" | .shl => "shlby" | .shr => "shrby" | .sar => "sar" | .byte => "byte"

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

/-- A node of `Kernel.lean` in the same text, where it is one over words. -/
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

/-- A kernel as the text has it: each body's lines, what it asks, the
    node that stops it and its next state; the kernel's own lines, its
    outputs, what it requires, each entry as the text has it. -/
structure Graph where
  modulus : Nat
  bodies : List (List String × List String × Option Nat × List Nat)
  nodes : List String
  outs : List Nat
  requires : List String

/-- A requirement that a node is not zero, as the text has it: the node,
    then the bytes it reverts with where it has any. -/
def askText : Nat × List Nat → String
  | (r, []) => toString r
  | (r, data) =>
    let byte (b : Nat) : String := String.ofList ((Nat.toDigits 16 (b / 16)) ++ (Nat.toDigits 16 (b % 16)))
    s!"{r}:{"".intercalate (data.map byte)}"

def askArgs (r : Nat) (data args : List Nat) : String :=
  askText (r,data) ++ String.join (args.map fun i => s!":{i}")

def Graph.print (c : Graph) : IO Unit := do
  if c.modulus == 0 then
    throw (IO.userError "the kernel's modulus is 0: `modulo` comes before any node, and names a number above 0")
  if c.modulus != Compiled.empty.modulus then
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

/-- What `exportGraph` prints: a kernel written with `Build`, or one of
    `Kernel.lean` read from a function, which has the text only while it
    is over words. A body asks only that nodes be nonzero, with fixed
    bytes; the kernel may also ask that a loop did not fail (`ran:`), or
    that under a node (`ranif:`). -/
class Exports (α : Type) where
  graph : α → Except String Graph

instance : Exports (K (List V)) where
  graph k :=
    let c := compile k
    pure ⟨c.modulus, c.bodies.map fun body => (body.nodes.map exportNode, [], none, body.next), c.nodes.map exportNode,
      c.outs, c.requires.map askText⟩

instance : Exports Kernel.Compiled where
  graph c := do
    let bodies ← c.bodies.mapM fun body => do
      if !body.anext.isEmpty || Kernel.upReqs (Kernel.downReqs body.requires) != body.requires then
        throw "the graph text has no line for a body with arrays, or one that asks beyond nodes that are nonzero"
      pure (← body.nodes.mapM exportKernelNode, (Kernel.downReqs body.requires).map askText, body.stop, body.next)
    let asks ← c.requires.mapM fun
      | .nonzero r data [] => pure (askText (r, data))
      | .ran r => pure s!"ran:{r}"
      | .ranIf g r => pure s!"ranif:{g}:{r}"
      | _ => throw "the graph text has no line for a requirement that reverts with the words of nodes"
    pure ⟨c.modulus, bodies, ← c.nodes.mapM exportKernelNode, c.outs, asks⟩

/-- Print a kernel for the optimizer. -/
def exportGraph {α : Type} [Exports α] (k : α) : IO Unit :=
  match Exports.graph k with
  | .ok g => g.print
  | .error why => throw (IO.userError why)

def outText : Kernel.Out → String
  | .res j => s!"r {j}"
  | .word j => s!"w {j}"
  | .arr j => s!"a {j}"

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

/-- A node's line where a kernel keeps arrays: the lines above, and one
    for a loop or a call with arrays in its state, for an array made, set,
    chosen, a parameter, read or counted, and for the hash of the entries
    of one. -/
def exportArrayNode : Kernel.Node → Except String String
  | .loop b count init [] (.res j) => pure s!"L {b} {count} {j} {" ".intercalate (init.map toString)}"
  | .loop b count init [] (.word j) => pure s!"WL {b} {count} {j} {" ".intercalate (init.map toString)}"
  | .loop b count init ainit out =>
    pure s!"XL {b} {count} {outText out} {" ".intercalate (init.map toString)} | {" ".intercalate (ainit.map toString)}"
  | .call f args [] (.res j) => pure s!"call {f} {j} {" ".intercalate (args.map toString)}"
  | .call f args [] (.word j) => pure s!"wcall {f} {j} {" ".intercalate (args.map toString)}"
  | .call f args aargs out =>
    pure s!"xcall {f} {outText out} {" ".intercalate (args.map toString)} | {" ".intercalate (aargs.map toString)}"
  | .alit table => pure (" ".intercalate ("alit" :: table.map hexDigits))
  | .anew n v => pure s!"anew {n} {v}"
  | .aset a i v => pure s!"aset {a} {i} {v}"
  | .aite c x y => pure s!"aite {c} {x} {y}"
  | .avar j => pure s!"AV {j}"
  | .aget a i => pure s!"aget {a} {i}"
  | .alen a => pure s!"alen {a}"
  | .pre p status parts lane => do
    let label := s!"pre {p.addr} {if lane == 0 then status.toNat else lane+1}"
    if let [.bytePrefix a n] := parts then return s!"{label} 3 {a} {n}"
    if let [.arr a s n 32] := parts then return s!"{label} 2 {a} {s} {n}"
    if let [.data o n] := parts then return s!"{label} 1 {o} {n}"
    let xs ← parts.mapM fun
      | .word x 0 32 => pure (toString x)
      | _ => throw "precompile input must be whole words or one calldata slice"
    return " ".intercalate (label :: "0" :: xs)
  | .hashOf [.data o n] => pure s!"hdata {o} {n}"
  | .hashOf [.word x 0 32, .data o n] => pure s!"hdata {o} {n} {x}"
  | .hashOf [.arr a start count width] => pure s!"harr {a} {start} {count} {width}"
  | n => exportKernelNode n

/-- Print a kernel that keeps arrays for the optimizer: a body's arrays
    after a turn on an `AN` line before its `N`. A body asks only that
    nodes be nonzero, with fixed bytes; the kernel may also ask that a
    loop did not fail (`ran:`), or that under a node (`ranif:`). -/
def exportArrays (k : Kernel.Compiled) : IO Unit := do
  let put (n : Kernel.Node) : IO Unit :=
    match exportArrayNode n with
    | .ok line => IO.println line
    | .error why => throw (IO.userError why)
  if k.modulus != Compiled.empty.modulus then
    IO.println s!"P {hexDigits k.modulus}"
  for b in k.bodies do
    IO.println "B"
    for n in b.nodes do put n
    unless b.requires.isEmpty do
      let asks ← b.requires.mapM fun
        | .nonzero r data args => pure (askArgs r data args)
        | .ran r => pure s!"ran:{r}"
        | _ => throw (IO.userError "a turn can ask for a word or an unconditional inner loop")
      IO.println ("Q " ++ " ".intercalate asks)
    if let some s := b.stop then IO.println s!"stop {s}"
    if !b.anext.isEmpty then IO.println ("AN " ++ " ".intercalate (b.anext.map toString))
    IO.println ("N " ++ " ".intercalate (b.next.map toString))
  for n in k.nodes do put n
  IO.println ("O " ++ " ".intercalate (k.outs.map toString))
  let mut asks := #[]
  for q in k.requires do
    match q with
    | .nonzero r data args => asks := asks.push (askArgs r data args)
    | .ran r => asks := asks.push s!"ran:{r}"
    | .ranIf g r => asks := asks.push s!"ranif:{g}:{r}"
  if !asks.isEmpty then IO.println ("Q " ++ " ".intercalate asks.toList)

/-- Print a contract for the optimizer: each function's selector on an `X`
    line, then the function as `exportGraph` prints it. -/
def exportContract {α : Type} [Exports α] (fs : List (Nat × α)) : IO Unit := do
  for (sel, k) in fs do
    IO.println s!"X {hexDigits sel}"
    exportGraph k

end Adder
