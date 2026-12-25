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

/-- Take a build with a region in place of the one that is there, if it is
    better by the same objective and the checker follows it.
    `Witness.graph` and what else is of the source stay those of the source. -/
def region (args : List String) (optimize : List String → IO Unit) : IO (Option Nat) := do
  try
    let (entry,g) ← IO.ofExcept (Tarn.Tx.DAG.lowerMany _root_.@ENTRY@.ap)
    let made ← match Tarn.Tx.DAG.Sharing.find entry g.nodes.toArray with
      | .ok (some made) => pure made
      | .ok none => IO.println "  [region] none: no steps that three places share"; return none
      | .error why => IO.println s!"  [region] none: {why}"; return none
    Tarn.Tx.DAG.writeRegion "Shared" g made
    (← IO.getStdout).flush
    match args with
    | cmd :: _ :: out :: _ :: options =>
      optimize ([cmd,"../out/Shared.graph",out,"Shared"] ++ options ++ ["--region","../out/Shared.region.graph","--beside","../out/Witness.price"])
    | _ => throw (IO.userError "expected a graph, a directory and a name")
    unless ← System.FilePath.pathExists "../out/Shared.hex" do drop beside; return none
    Tarn.Tx.DAG.emitRegion "Shared" made (ns := "@NAMESPACE@")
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
  let linear := linear_methods% _root_.@ENTRY@
  drop beside
  IO.FS.withFile "../out/Witness.graph" .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try Tarn.exportGraph _root_.@ENTRY@.ap finally discard <| IO.setStdout out
  let emit := Tarn.Tx.DAG.emitEntry "Witness" "Witness" _root_.@ENTRY@.read image.length "@NAMESPACE@"
  optimize args
  -- Code is shared whatever a call pays for size, or over the limit of a
  -- deployed code. A region runs in no code that has an image after it.
  let small := (args.dropWhile (· != "--small"))[1]? == some "1"
  let over := ((← IO.FS.readFile "../out/Witness.price").splitOn "\n").contains "over 1"
  let region := if image.isEmpty && (small || over) then region args optimize else pure none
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
  -- The entry that `tx_segments` checks: `Tidying.find`'s, or what `fuse`
  -- leaves. tarn compares the number with the names in Statements. After it
  -- stands how many methods are asked for one after another.
  IO.println s!"blocks {blocks.getD _root_.@ENTRY@.read.tidied.1.body.methods.length} {linear}"
