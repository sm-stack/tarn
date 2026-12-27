/- Export the entry's graph, lay it out with the command in the arguments
   and emit the certificate, all from one import of Main. -/
import Main
import Tarn.Tx.Generate
import Tarn.Tx.Segments
open scoped Tarn.Tx.DAG

/-- What a build with a region has beside `Witness`: `Shared` is its code and
    what calls the region, and `Shared.region` the region. -/
def beside : List String :=
  (["hex","lean","gas","plan","sites"] ++ ["graph","low","ir","facts","rewrite"].flatMap fun x => [x,"region." ++ x]).map ("../out/Shared." ++ ·)

def drop (files : List String) : IO Unit := do
  for file in files do if ← System.FilePath.pathExists file then IO.FS.removeFile file

/-- What a build starts from: the entry, its graph and what the witness says
    of the order that it asks for the methods in. -/
structure Start where
  entry : Tarn.Tx.DAG.Entry
  graph : Tarn.Graph
  asks : String := ""

/-- The entry with its methods in the order that `tarn` gives, or none where it
    keeps that of the source. -/
def ordered (cmd : String) (options : List String) (source : Start) : IO (Option Start) := do
  let (n,first) := table_of% _root_.@ENTRY@
  if n == 0 then return none
  try
    let sels ← IO.ofExcept (Tarn.Tx.DAG.Asking.selectors source.entry first n)
    let out ← IO.Process.output {cmd, args := (["__ask"] ++ options ++ ["--"] ++ sels.map toString).toArray}
    unless out.exitCode == 0 do throw (IO.userError out.stderr)
    let some t ← IO.ofExcept (Tarn.Tx.DAG.Asking.Asks.read out.stdout) | return none
    let r ← IO.ofExcept (Tarn.Tx.DAG.Asking.arrange source.entry source.graph first n t)
    IO.ofExcept (r.holds source.entry)
    IO.println s!"  [dispatch] {t.describe}"
    return some {entry := r.entry, graph := r.graph, asks := s!"def asks : Asking.Asks := {t.render}\n"}
  catch why =>
    IO.println s!"  [dispatch] in the order of the source: {why}"
    return none

/-- A selector as `tarn` finds it in the trace, to say the method. -/
def named : Option Nat → String
  | some id => "0x" ++ String.ofList (List.replicate (8-(Nat.toDigits 16 id).length) '0' ++ Nat.toDigits 16 id)
  | none => "code of no method"

/-- Take a build with a region in place of the one that is there, if it is
    better by the same objective and the checker follows it.
    `Witness.graph` and what else is of the source stay those of the source. -/
def region (args : List String) (optimize : List String → IO Unit) (start : Start) (over : Bool) : IO (Option Nat) := do
  try
    -- Under the limit an entry with a loop stays as it is.
    let loops := (Tarn.Tx.DAG.Asking.looped start.entry).map named
    if !over && !loops.isEmpty then
      IO.println s!"  [region] none: a loop in {", ".intercalate loops}"
      return none
    let made ← match Tarn.Tx.DAG.Sharing.find start.entry start.graph.nodes.toArray with
      | .ok (some made) => pure made
      | .ok none => IO.println "  [region] none: no steps that three places share"; return none
      | .error why => IO.println s!"  [region] none: {why}"; return none
    Tarn.Tx.DAG.writeRegion "Shared" start.graph made
    (← IO.getStdout).flush
    match args with
    | cmd :: _ :: out :: _ :: options =>
      optimize ([cmd,"../out/Shared.graph",out,"Shared"] ++ options ++ ["--region","../out/Shared.region.graph","--beside","../out/Witness.price"])
    | _ => throw (IO.userError "expected a graph, a directory and a name")
    unless ← System.FilePath.pathExists "../out/Shared.hex" do drop beside; return none
    Tarn.Tx.DAG.emitRegion "Shared" made (ns := "@NAMESPACE@") (more := start.asks)
    for x in ["hex","lean","gas","plan","sites"] do IO.FS.rename s!"../out/Shared.{x}" s!"../out/Witness.{x}"
    return some made.split.entry.body.methods.length
  catch why =>
    IO.println s!"  [region] not used: {why}"
    (← IO.getStdout).flush
    drop beside
    return none

def main (args : List String) : IO Unit := do
  let cmd :: args := args | throw (IO.userError "expected the optimizer command")
  -- Initcode that the entry's creations run follows the code.
  let image := embedded_image% _root_.@ENTRY@
  let args := if image.isEmpty then args else args ++ ["--image",toString image.length]
  let digits (n : Nat) := String.ofList [Nat.digitChar (n / 16 % 16),Nat.digitChar (n % 16)]
  IO.FS.writeFile "../out/Embedded.hex" (String.join (image.map digits))
  -- The child prints the trace on this process's output.
  let optimize (args : List String) := do
    let code ← (← IO.Process.spawn { cmd, args := args.toArray }).wait
    unless code == 0 do throw (IO.userError s!"the optimizer exited with {code}")
  let (entry,graph) ← IO.ofExcept (Tarn.Tx.DAG.lowerMany _root_.@ENTRY@.ap)
  let source : Start := {entry, graph}
  -- Code is shared whatever a call pays for size, or over the limit of a
  -- deployed code. A region runs in no code that has an image after it.
  let small := (args.dropWhile (· != "--small"))[1]? == some "1"
  let build (start : Start) : IO Nat := do
    drop beside
    let graph ← IO.ofExcept (Tarn.Tx.DAG.redraw start.entry start.graph)
    IO.FS.withFile "../out/Witness.graph" .write fun h => do
      let out ← IO.setStdout (.ofHandle h)
      try graph.print finally discard <| IO.setStdout out
    let emit := Tarn.Tx.DAG.emitEntry "Witness" "Witness" start.entry image.length "@NAMESPACE@" start.asks
    (← IO.getStdout).flush
    optimize args
    let over := ((← IO.FS.readFile "../out/Witness.price").splitOn "\n").contains "over 1"
    let region := if image.isEmpty && (small || over) then region args optimize start over else pure none
    if !image.isEmpty && (small || over) then
      IO.println "  [region] none: an embedded contract follows the code"
    let mut blocks ← region
    if blocks.isNone then
      try emit catch why =>
        -- The optimizer writes the sites where it shared code.
        unless ← System.FilePath.pathExists "../out/Witness.sites" do throw why
        IO.println s!"  [outline] not used, this is the build for gas. The checker did not follow the shared code: {why}"
        (← IO.getStdout).flush
        optimize (args ++ ["--small","0","--fit","0","--max-regress","0"])
        -- The region was compared with a code that is out now.
        blocks ← region
        if blocks.isNone then emit
    let (steps,of) := Tarn.Tx.DAG.Asking.longest start.entry
    IO.println s!"  [proof] {steps} steps in the largest declaration that follows the source{(of.map fun id => ", of " ++ named (some id)).getD ""}"
    -- The entry that `tx_segments` checks: `Tidying.find`'s, or what `fuse`
    -- leaves. tarn compares the number with the names in Statements.
    return blocks.getD start.entry.tidied.1.body.methods.length
  let blocks ← match ← ordered cmd (args.drop 4) source with
    | none => build source
    | some start =>
      try build start catch why =>
        IO.println s!"  [dispatch] in the order of the source, the other one was not followed: {why}"
        build source
  IO.println s!"blocks {blocks}"
