/- Cut the entry into a router and facets, lay each out with the command in
   the arguments and write the modules that prove them. It runs where the code
   is over the limit of a deployed code however much it shares.

   `tarn` says which methods leave (`facets.rs`). A facet lies at the address
   that CREATE2 gives its code, and that code reads the immutable words after
   the router's. So the router comes first with other addresses of the same
   length, then the facets, and then the router with theirs. -/
import Main
import Tarn.Tx.Splitting
import Tarn.Tx.Segments

/- A namespace of the library and no `open`, since a contract can have any name
   at the root. A name that both have is this one here, and never ambiguous. -/
namespace Tarn.Tx.DAG.Splits

open Lean Elab Term in
/-- The name of the initcode after the code of a source, if it has one. -/
elab "image_name% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  return toExpr ((← runImage (name ++ `stdCore)).map toString)

open Lean Elab Term in
/-- How many immutable words follow it, if it reads any. -/
elab "words_of% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  return toExpr (← runWords (name ++ `stdCore))

def source := "_root_.@ENTRY@"

/-- What the modules of the router and the facets are in: `Bundled.` -/
def pre := "@SPACE@."

def ended (code : UInt32) (said := "") : IO Unit := do
  unless code == 0 do throw (.userError s!"the optimizer exited with {code}{said}")

def ask (cmd : String) (args : List String) : IO String := do
  let out ← IO.Process.output {cmd, args := args.toArray}
  unless out.exitCode == 0 do throw (.userError out.stderr.trimAscii.toString)
  return out.stdout.trimAscii.toString

def codeOf (name : String) : IO (List Nat) :=
  return Tarn.Kernel.Gen.fromHex (← IO.FS.readFile s!"../out/{name}.hex").trimAscii.toString

def hex (xs : List Nat) : String :=
  String.join (xs.map fun n => String.ofList [Nat.digitChar (n / 16 % 16),Nat.digitChar (n % 16)])

/-- The bytes of `cut` laid out. -/
def lay (cmd : String) (options : List String) (name : String) (cut : Split.Cut) : IO (List Nat) := do
  let graph ← IO.ofExcept (redraw cut.entry cut.graph)
  IO.FS.withFile s!"../out/{name}.graph" .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try graph.print finally discard <| IO.setStdout out
  (← IO.getStdout).flush
  let args := #["lean",s!"../out/{name}.graph","../out",name] ++ options.toArray
  -- A trial. What is kept of the traces is one line for each code.
  let out ← IO.Process.output {cmd, args}
  ended out.exitCode s!", asked for {name}: {out.stderr}"
  codeOf name

structure Facet where
  takes : List Nat
  cut : Split.Cut
  held : Split.Held
  code : List Nat
  runtime : List Nat
  address : Nat

def run (args : List String) : IO Unit := do
  let cmd :: whole :: room :: limit :: options := args | throw (.userError "expected the optimizer command, two sizes and a limit")
  let some limit := limit.toNat? | throw (.userError "a limit")
  let some room := room.toNat? | throw (.userError "a limit of the router")
  let some size := whole.toNat? | throw (.userError "a size")
  let (n,first) := table_of% _root_.@ENTRY@
  let image := embedded_image% _root_.@ENTRY@
  let form : Split.Form := ⟨(image_name% _root_.@ENTRY@).map ("_root_." ++ ·),words_of% _root_.@ENTRY@⟩
  let words := form.words.getD 0
  let (entry,graph) ← IO.ofExcept (lowerMany _root_.@ENTRY@.ap)
  let methods ← IO.ofExcept (Split.methods entry graph first n)
  let said := methods.map fun m => s!"{m.selector}:{m.steps}:{m.like}:{m.stays.getD ""}"
  -- The router has the image after its code, and a facet none.
  let mine := options ++ (if image.isEmpty then [] else ["--image",toString image.length])
  let small := options.filter (· != "--fit") != options
  let theirs := (if small then (options.takeWhile (· != "--fit")) ++ ["--fit",toString (limit-12)] ++ (options.dropWhile (· != "--fit")).drop 2
    else options) ++ ["--marked","1"]
  -- Stand-ins for the addresses, of twenty bytes like most of them.
  let stand (i : Nat) := 0x9f3c1b7ad25e8846f0137c9be45d2a6183cf57ae + i
  -- What is called most is asked for first.
  let weight (m : Split.Known) : Nat := ((options.filterMap fun x => match x.splitOn "=" with
    | [id,n] => if Split.hexOf 4 m.selector == id then n.toNat? else none
    | _ => none).head?).getD 1
  let order := ((List.range n).mergeSort fun a b => ((methods[b]?).map weight).getD 0 ≤ ((methods[a]?).map weight).getD 0)
  let place (m : Nat) := (methods[m]?).map (·.selector)
  let router (to : List (Nat × List Nat)) := Split.router entry graph first n order fun m =>
    ((place m).bind fun s => to.find? (·.2.contains s)).map (·.1)
  let mut (gone,size) := (0,size)
  let mut takes : List (List Nat) := []
  let mut found := false
  for _ in [0:n+1] do
    let plan ← ask cmd (["__split",whole,toString gone,toString size,toString room] ++ options ++ ["--"] ++ said)
    takes := (plan.splitOn "\n").map fun line => (line.splitOn " ").filterMap String.toNat?
    gone := (takes.map (·.length)).sum
    let (cut,_) ← IO.ofExcept (router (takes.mapIdx fun i xs => (stand i,xs)))
    size := (← lay cmd mine "Witness" cut).length
    if size ≤ room then
      found := true
      break
  unless found do throw (.userError "no router within the limit")
  let mut facets : Array Facet := #[]
  let mut last : Option (Split.Cut × Split.Routed) := none
  -- The length of the router is in each facet, and so in its address.
  for _ in [0:4] do
    let base := size + image.length
    facets := #[]
    let mut todo := takes
    while !todo.isEmpty do
      let xs :: rest := todo | break
      let name := s!"Facet{facets.size}"
      let places := order.filter fun m => (place m).any xs.contains
      let (cut,held) ← IO.ofExcept (Split.facet entry graph first n places base words)
      let code ← lay cmd theirs name cut
      if limit < code.length + 12 then
        if xs.length < 2 then throw (.userError s!"a facet of one method has {code.length} B, and a code may have {limit}")
        todo := xs.take (xs.length/2) :: xs.drop (xs.length/2) :: rest
        continue
      unless Tarn.EVM.marks code 0 0 do throw (.userError s!"no place for the marks of {name}")
      let runtime := Tarn.EVM.mark (code.length/256) (code.length%256) code 0 0
      IO.FS.writeFile s!"../out/{name}.runtime.hex" (hex runtime)
      let said ← ask cmd ["__create2",s!"../out/{name}.runtime.hex"]
      let address := (Tarn.Kernel.Gen.fromHex ((said.drop 2).toString.toLower)).foldl (256 * · + ·) 0
      facets := facets.push {takes := held.takes, cut, held, code, runtime, address}
      todo := rest
    takes := facets.toList.map (·.takes)
    let (cut,routed) ← IO.ofExcept (router (facets.toList.map fun f => (f.address,f.takes)))
    let now := (← lay cmd mine "Witness" cut).length
    if now == size then
      last := some (cut,routed)
      break
    size := now
  let some (cut,routed) := last | throw (.userError "the length of the router does not settle with the addresses of its facets")
  if room < size then throw (.userError s!"the router has {size} B with the addresses of its facets, and may have {room}")
  let base := size + image.length
  let to := facets.toList.map fun f => (f.address,f.takes)
  IO.ofExcept (cut.routes routed entry to)
  let opens := "open Tarn hiding dispatch\nopen Tarn.Tx Tarn.Tx.DAG\nopen Tarn.EVM (Runs RunsBundle)\n\n"
  let head (what : String) (imports : List String) :=
    s!"/- Generated by tarn build. Do not edit.\n   {what} -/\n" ++ String.join (imports.map fun x => s!"import {x}\n") ++ opens
  emitEntry "Witness" "Witness" cut.entry image.length "@NAMESPACE@"
  IO.FS.writeFile "../out/Router.lean" (head "What the router does, in the terms of the reader." ["Main","Tarn.Tx.Split"] ++
    Split.sourceText (pre ++ "Router") cut form)
  for f in facets, i in [0:facets.size] do
    let name := s!"Facet{i}"
    IO.ofExcept (f.cut.serves f.held entry first base words)
    emitEntry name name f.cut.entry 0 (pre ++ name)
    let witness := (← IO.FS.readFile s!"../out/{name}.lean").splitOn "\n" |>.filter (!·.startsWith "import ") |> "\n".intercalate
    IO.FS.writeFile s!"../out/{name}.lean" (head "A facet: what it does, its code, and that it takes its methods from the router."
        ["Main","Tarn.Tx.Split","Tarn.Tx.Segments"] ++
      Split.sourceText (pre ++ name) f.cut ⟨none,none⟩ ++ witness ++ s!"\nnamespace {pre ++ name}\n" ++
      Split.codeText (pre ++ name) (pre ++ name) f.cut ++
      Split.takesText f.cut f.held source first (form.image.getD "[]") base words f.code f.runtime ++ s!"/-- Where the router looks for it. -/\ndef address : Nat := {Split.address f.address}\nend {pre ++ name}\n")
    IO.println s!"  [facets] {name} at {Split.address f.address}, {f.runtime.length} B: {", ".intercalate (f.takes.map fun s => Split.hexOf 4 s)}"
  IO.FS.writeFile "../out/Bundled.lean" (head "The code of the router, and that it and its facets do what the source says."
      (["Main",pre ++ "Router","@WITNESS@"] ++ (List.range facets.size).map (s!"{pre}Facet{·}") ++ ["Tarn.Tx.Segments"]) ++
    Split.bundleText "@SPACE@" "@NAMESPACE@" cut routed source form base (facets.toList.mapIdx fun i f => (s!"{pre}Facet{i}",f.address,f.takes)))
  IO.println s!"  [facets] the router, {size} B: {n - gone} of {n} methods"
  for f in facets, i in [0:facets.size] do
    IO.FS.writeFile s!"../out/Facet{i}.hex" (hex f.runtime)
    IO.FS.removeFile s!"../out/Facet{i}.runtime.hex"
    IO.println s!"facet {Split.address f.address} Facet{i}.hex {" ".intercalate (f.takes.map (Split.hexOf 4))}"

end Tarn.Tx.DAG.Splits

def main := Tarn.Tx.DAG.Splits.run
