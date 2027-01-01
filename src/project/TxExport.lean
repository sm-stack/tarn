/- Export the entry's graph, lay it out with the command in the arguments
   and emit the certificate, all from one import of Main. -/
import Main
import Tarn.Tx.Generate
import Tarn.Tx.Segments
open scoped Tarn.Tx.DAG

/-- What a build with a region has beside `Witness`: `Shared` is its code and
    what calls the region, and `Shared.region` the region. -/
def beside : List String :=
  (["hex","lean","gas","plan","sites","unified","under","local"] ++ ["graph","low","ir","facts","rewrite"].flatMap fun x => [x,"region." ++ x]).map ("../out/Shared." ++ ·)

def drop (files : List String) : IO Unit := do
  for file in files do if ← System.FilePath.pathExists file then IO.FS.removeFile file

/-- With `TARN_TIME=1` a line of the trace says how long `run` took. -/
def timed (what : String) (run : Unit → IO α) : IO α := do
  unless (← IO.getEnv "TARN_TIME") == some "1" do return ← run ()
  let start ← IO.monoMsNow
  let made ← run ()
  let ms := (← IO.monoMsNow) - start
  IO.println s!"  [time] {what}: {ms/1000}.{ms/100%10}{ms/10%10}{ms%10} s"
  (← IO.getStdout).flush
  return made

/-- That the optimizer has no layout, which is its exit code 1. -/
def noLayout := "the optimizer exited with 1"

/-- Take the exit code of the optimizer. Of all errors here only a refusal is
    a `userError`: that of a layout, and those of the reader and the checker.
    With another code the optimizer found a bug of its own, crashed or was
    stopped, and then nothing is known of the layout. -/
def ended (code : UInt32) (said := "") : IO Unit := do
  if code == 1 && said.isEmpty then throw (.userError noLayout)
  unless code == 0 do throw (.otherError code s!"the optimizer exited with {code}{said}")

/-- What `why` says if it is a refusal, so that another code can stand in. Any
    other error goes on and ends the build. In a strict build so does a code
    that the checker did not follow, `what`, since the optimizer made it. -/
def refusal (strict : Bool) (what : String) (why : IO.Error) : IO String := do
  let .userError said := why | throw why
  if strict && said != noLayout then
    throw (.otherError 1 s!"the checker did not follow {what}, and a strict build takes no other code: {said}")
  return said

/-- Read a redraw request only beside the graph that made it. -/
def higher (dir name : String) (under : List Nat) : IO (Option (List Nat)) := do
  let file := s!"{dir}/{name}.under"
  unless ← System.FilePath.pathExists file do return none
  let some least := ((← IO.FS.readFile file).trimAscii.toString.splitOn " ").mapM (·.toNat?)
    | throw (.protocolError 1 s!"the room below the buffers is not read: {file}")
  let next := least.zipIdx.map fun (from_,i) => max from_ (under.getD i 0)
  return if next == under then none else some next

partial def roomy (dir name : String) (run : List Nat → Bool → IO α)
    (under : List Nat := []) (left := 4) : IO (List Nat × Bool × α) := do
  try return (under, left == 0, ← run under (left == 0))
  catch why =>
    let .userError said := why | throw why
    if said != noLayout || left == 0 then throw why
    let some next ← higher dir name under | throw why
    IO.println s!"  [room] the buffers start at {next} or higher"
    (← IO.getStdout).flush
    roomy dir name run next (left-1)

def drawingRank (dir : String) : IO Nat := do
  let rows := (← IO.FS.readFile s!"{dir}/Witness.price").splitOn "\n"
  let some row := rows.find? (·.startsWith "rank ") | throw (.protocolError 1 "missing drawing price")
  let some n := (row.drop 5).toString.toNat? | throw (.protocolError 1 "invalid drawing price")
  pure n

-- Keep backups outside the disposable candidate tree. If rollback itself
-- fails, the surviving files are available at the reported path.
def restoreDrawing (backup : String) (installed saved : List String) : IO Unit := do
  try
    for name in installed do IO.FS.removeFile s!"../out/{name}"
    for name in saved do IO.FS.rename s!"{backup}/{name}" s!"../out/{name}"
    IO.FS.removeDir backup
  catch err =>
    throw (.otherError 1 s!"cannot restore drawing, backups retained at {backup}: {err}")

/-- Install only the selected drawing. All renames stay on the output volume.
    Restore the previous files if a rename fails, including optional sidecars
    which the winning layout omitted. Withdraw Witness.hex first and publish
    it last, so the runtime is the commit point for a complete drawing. -/
def installDrawing (dir backup : String) : IO Unit := do
  let files := (← System.FilePath.readDir dir).toList.map (·.fileName)
  let runtime := "Witness.hex"
  unless files.contains runtime do throw (.protocolError 1 "missing runtime for drawing")
  let files := files.filter fun name => name != runtime && name != "Witness.stable"
  let optional := ["packed","satellites","local","sites","unified","heads","rewrite","low",
    "lean","under","rom.hex","reloc","cost","scout"].map ("Witness." ++ ·)
  let names := runtime :: (files ++ optional).eraseDups
  -- Let the destination filesystem resolve case aliases and dangling links.
  let replace ← names.filterM fun name => do
    match ← (System.FilePath.symlinkMetadata s!"../out/{name}").toBaseIO with
    | .error (.noFileOrDirectory ..) => return false
    | .error err => throw err
    | .ok info =>
      unless info.type == .file do
        throw (.otherError 1 s!"cannot replace non-file output ../out/{name}")
      return true
  IO.FS.createDir backup
  let saved ← IO.mkRef []
  let installed ← IO.mkRef []
  try
    for name in replace do
      IO.FS.rename s!"../out/{name}" s!"{backup}/{name}"
      saved.modify (name :: ·)
    for name in files ++ [runtime] do
      IO.FS.rename s!"{dir}/{name}" s!"../out/{name}"
      installed.modify (name :: ·)
  catch err =>
    restoreDrawing backup (← installed.get) (← saved.get)
    throw err
  for name in replace do IO.FS.removeFile s!"{backup}/{name}"
  IO.FS.removeDir backup

/-- A successful redraw can still be sensitive to the final placement rules.
    Reuse it only when the optimizer confirmed the same search. Graph.print
    ends immediately before the first procedure hint, or at EOF. -/
def finalizeDrawing (dir : String) : IO Bool := do
  unless ← System.FilePath.pathExists s!"{dir}/Witness.stable" do return false
  let file := s!"{dir}/Witness.graph"
  let text ← IO.FS.readFile file
  let head := (text.splitOn "\nPROC ").headD ""
  let tail := text.drop head.length
  let graph := if tail.isEmpty then text ++ "PROC FINAL\n" else head ++ "\nPROC FINAL" ++ tail.toString
  IO.FS.writeFile file graph
  return true

def compareDrawings (run : String → List Nat → Bool → IO α) (next : List Nat) : IO (List Nat × α) := do
  let root := s!"../out/.draw-{← IO.monoNanosNow}"
  let raised := root ++ "/raised"
  let original := root ++ "/original"
  IO.FS.createDir root
  try
    IO.FS.createDir raised
    IO.FS.createDir original
    -- The sibling has its own drawing and trace. Join even on a refusal or
    -- crash, before inspecting files or removing either working directory.
    let other ← BaseIO.asTask (IO.FS.withIsolatedStreams (run original [] true).toBaseIO) .dedicated
    let result ← (roomy raised "Witness" (run raised) next 3).toBaseIO
    let (trace,prior) ← IO.wait other
    IO.print trace
    let publish := fun dir under value => do
      installDrawing dir (root ++ ".backup")
      pure (under,value)
    let old ← match prior with
      | .ok value => pure (some value)
      | .error (.userError _) => pure none
      | .error e => throw e
    let (under,last,value) ← match result with
      | .ok answer => pure answer
      | .error err =>
        let .userError msg := err | throw err
        if let some value := old then return ← publish original [] value
        let .error (.userError reason) := prior | throw err
        if msg == noLayout && reason == noLayout then throw err
        throw (.userError s!"{msg} (original drawing: {reason})")
    let rank ← drawingRank raised
    if let some value := old then
      if (← drawingRank original) ≤ rank then
        IO.println "  [room] keeping the cheaper original drawing"
        return ← publish original [] value
    if last then return ← publish raised under value
    if ← finalizeDrawing raised then return ← publish raised under value
    let final := root ++ "/final"
    IO.FS.createDir final
    publish final under (← run final under true)
  finally IO.FS.removeDirAll root

def bestDrawing (fast : Bool) (run : String → List Nat → Bool → IO α) : IO (List Nat × α) := do
  let direct := run "../out"
  try return ([], ← direct [] false)
  catch why =>
    let .userError said := why | throw why
    unless said == noLayout do throw why
    let some next ← higher "../out" "Witness" [] | throw why
    IO.println s!"  [room] the buffers start at {next} or higher"
    unless fast do return ← compareDrawings run next
    try
      let (under,_,value) ← roomy "../out" "Witness" direct next 3
      return (under,value)
    catch err =>
      let .userError msg := err | throw err
      IO.println s!"  [room] trying the original drawing after redraw refusal: {msg}"
      try return ([], ← direct [] true)
      catch other =>
        let .userError reason := other | throw other
        if msg == noLayout && reason == noLayout then throw other
        throw (.userError s!"{msg} (original drawing: {reason})")

/-- What a build starts from: the entry, its graph and what the witness says
    of the order that it asks for the methods in. -/
structure Start where
  entry : Tarn.Tx.DAG.Entry
  graph : Tarn.Graph
  asks : String := ""
  sites : Array Tarn.Tx.DAG.WordSite := #[]

/-- The entry with its methods in the order that `tarn` gives, or none where it
    keeps that of the source. -/
def ordered (cmd : String) (options : List String) (source : Start) : IO (Option Start) := do
  let (n,first) := table_of% _root_.@ENTRY@
  if n == 0 then return none
  try
    let sels ← IO.ofExcept (Tarn.Tx.DAG.Asking.selectors source.entry first n)
    let out ← IO.Process.output {cmd, args := (["__ask"] ++ options ++ ["--"] ++ sels.map toString).toArray}
    ended out.exitCode s!", asked for the order of the methods: {out.stderr}"
    let t ← match Tarn.Tx.DAG.Asking.Asks.read out.stdout with
      | .ok (some t) => pure t
      | .ok none => return none
      | .error why => throw (.protocolError 1 s!"the order of the methods is not read: {why}")
    let r ← IO.ofExcept (Tarn.Tx.DAG.Asking.arrange source.entry source.graph first n t)
    IO.ofExcept (r.holds source.entry)
    IO.println s!"  [dispatch] {t.describe}"
    return some {entry := r.entry, graph := r.graph, asks := s!"def asks : Asking.Asks := {t.render}\n"}
  catch why =>
    -- What the reader has no other order for has no code yet.
    IO.println s!"  [dispatch] in the order of the source: {← refusal false "" why}"
    return none

/-- A selector as `tarn` finds it in the trace, to say the method. -/
def named : Option Nat → String
  | some id => "0x" ++ String.ofList (List.replicate (8-(Nat.toDigits 16 id).length) '0' ++ Nat.toDigits 16 id)
  | none => "code of no method"

/-- What finds a region for an entry, given where its buffers have to start. -/
abbrev Finder := List Nat → IO (Except String (Option Tarn.Tx.DAG.Sharing.Made))

/-- One that keeps what it found for the buffers as they are, since the scout and
    the build with a region both ask and it can take minutes. -/
def finder (start : Start) : IO Finder := do
  let kept ← IO.mkRef none
  return fun under => do
    if let (true,some found) := (under.isEmpty,← kept.get) then return found
    let found ← timed "Sharing.find" fun _ => pure (Tarn.Tx.DAG.Sharing.find start.entry start.graph.nodes.toArray under)
    if under.isEmpty then kept.set (some found)
    return found

/-- Lay out `Witness`, unless a few layouts say that the code is too far over the
    limit for the full search to find one that fits: whether they did. They have
    not seen what a region saves, so where the entry has one they look at the
    code with it as well, and the full search follows if that is small enough.
    The line is for the trace, and `Witness.scout` tells `tarn` the bytes with
    nothing shared, as the code of a build that does not fit has them. -/
def oversized (args scout : List String) (optimize : List String → IO Unit) (start : Start) (find : Finder) (regional : Bool) : IO Bool := do
  let read (name : String) : IO (Option (Nat × Nat)) := do
    let file := s!"../out/{name}.scout"
    unless ← System.FilePath.pathExists file do return none
    let some [least,most,_] := ((← IO.FS.readFile file).trimAscii.toString.splitOn " ").mapM (·.toNat?)
      | throw (.protocolError 1 s!"what the scout says is not read: {file}")
    return some (least,most)
  optimize (args ++ scout)
  let some (alone,most) ← read "Witness" | return false
  let mut least := alone
  let again : IO Bool := do
    drop ["../out/Witness.scout"]
    optimize args
    return false
  if regional then
    match ← find [] with
    | .ok none => pure ()
    | .error why =>
      -- Nothing is known of what a region saves.
      IO.println s!"  [region] none for the scout, so the code is searched in full: {why}"
      (← IO.getStdout).flush
      return ← again
    | .ok (some made) =>
      Tarn.Tx.DAG.writeRegion "Shared" start.graph made
      match args with
      | cmd :: _ :: out :: _ :: options =>
        optimize ([cmd,"../out/Shared.graph",out,"Shared"] ++ options ++ ["--region","../out/Shared.region.graph"] ++ scout)
      | _ => throw (.otherError 1 "expected a graph, a directory and a name")
      let found ← read "Shared"
      drop (["../out/Shared.scout","../out/Shared.price"] ++ beside)
      let some (entered,_) := found | return ← again
      least := min least entered
  IO.println s!"  [split] scout {least} B over {most} B"
  (← IO.getStdout).flush
  return true

/-- Take a build with a region in place of the one that is there, if it is
    better by the same objective and the checker follows it.
    `Witness.graph` and what else is of the source stay those of the source.
    Where the checker does not follow a body for copies laid out in different
    ways, the build is made `again` without them. -/
partial def region (strict : Bool) (args : List String) (optimize : List String → IO Unit) (start : Start)
    (find : Finder) (again : Bool := false) : IO (Option Nat) := do
  let result ← try
    let first ← match ← find [] with
      | .ok (some made) => pure made
      | .ok none => IO.println "  [region] none: no steps that three places share"; return none
      | .error why => IO.println s!"  [region] none: {why}"; return none
    let made ← IO.mkRef first
    discard <| roomy "../out" "Shared" fun under _ => do
      unless under.isEmpty do
        -- The region has no buffer: else its callers have fewer than the entry.
        unless under.length == first.tidied.entry.body.buffers do throw (.userError "a buffer in the region has no room below it")
        match ← find under with
        | .ok (some more) => made.set more
        | .ok none => throw (.userError "no region once the buffers start higher")
        | .error why => throw (.userError why)
      let made ← made.get
      timed "Lean export (Shared.graph)" fun _ => Tarn.Tx.DAG.writeRegion "Shared" start.graph made
      (← IO.getStdout).flush
      match args with
      | cmd :: _ :: out :: _ :: options =>
        optimize ([cmd,"../out/Shared.graph",out,"Shared"] ++ options ++ ["--region","../out/Shared.region.graph","--beside","../out/Witness.price"])
      | _ => throw (.otherError 1 "expected a graph, a directory and a name")
    let made ← made.get
    unless ← System.FilePath.pathExists "../out/Shared.hex" do drop beside; return none
    -- The optimizer omits the code declaration only past the witness limit.
    -- An oversized regional candidate cannot replace a deployable entry.
    unless ← System.FilePath.pathExists "../out/Shared.lean" do drop beside; return none
    timed "Lean witness (emitRegion)" fun _ => Tarn.Tx.DAG.emitRegion "Shared" made (ns := "@NAMESPACE@") (more := start.asks) (data := some @IMMUTABLE_BYTES@)
    drop ["../out/Witness.unified","../out/Witness.local"]
    for x in ["hex","lean","gas","plan","sites","unified"] do
      if x != "unified" || (← System.FilePath.pathExists "../out/Shared.unified") then
        IO.FS.rename s!"../out/Shared.{x}" s!"../out/Witness.{x}"
    return some made.split.entry.body.methods.length
  catch why => refusal strict "the region" why
  let unified ← System.FilePath.pathExists "../out/Shared.unified"
  drop beside
  if unified && !again then
    IO.println s!"  [region] again without bodies for copies laid out in different ways. The checker did not follow the code: {result}"
    (← IO.getStdout).flush
    return ← region strict (args ++ ["--unify","0"]) optimize start find true
  IO.println s!"  [region] not used: {result}"
  (← IO.getStdout).flush
  return none

open Lean Elab in
elab "packable% " entry:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo entry
  let some (.defnInfo d) := (← getEnv).find? name | return toExpr false
  return toExpr (d.value.consumeMData.isAppOf ``Tarn.Tx.View.toTx)

/-- A nested build inside a turn counts once in the source, even if it
    lowers to several loops. Give the planner the next named step. -/
private partial def turnAnchors (top : Nat) (p : Tarn.Tx.DAG.Grow)
    (parent : Option Nat := none) (skip := 0) (pending := false) : IO Unit := do
  let some (step,rest) := p.splitAt top 1 | return
  let mut resume := pending || (step matches .built .. | .take ..)
  let anchor ← match step with
    | .loop h cursor (.bytes 0) body _ => do
      if cursor == top then turnAnchors top body (some h.i)
      pure (some h.i)
    | .peek 0 _ _ _ j _ | .read (.data ..) j _ => pure (some j)
    | _ => pure none
  if let some j := anchor then
    if resume then
      if let some i := parent then IO.println s!"PROC TURN {i} {skip} {j}"
      resume := false
  turnAnchors top rest parent (skip+1) resume

def main (args : List String) : IO Unit := do
  let cmd :: args := args | throw (IO.userError "expected the optimizer command")
  -- Initcode that the entry's creations run follows the code.
  let image := embedded_image% _root_.@ENTRY@
  -- What the code may have, for a search that may end early. A build that may not be split
  -- has none.
  let scout := (args.dropWhile (· != "--scout")).take 2
  let args := args.takeWhile (· != "--scout") ++ (args.dropWhile (· != "--scout")).drop 2
  let args := if image.isEmpty then args else args ++ ["--image",toString image.length]
  let digits (n : Nat) := String.ofList [Nat.digitChar (n / 16 % 16),Nat.digitChar (n % 16)]
  IO.FS.writeFile "../out/Embedded.hex" (String.join (image.map digits))
  -- The child prints the trace on this process's output.
  let optimize (args : List String) := do
    let dir := args[2]?.getD "../out"
    let comparing := dir != "../out"
    let stem := dir ++ "/" ++ args[3]?.getD "Witness"
    let run (off : Nat) := do
      -- A retry can choose an ordinary layout. Only the current candidate
      -- may select a special witness path, including on an offset redraw.
      drop [stem ++ ".packed",stem ++ ".satellites",stem ++ ".local"]
      let args := args ++ ["--zero-offset",toString off]
      unless comparing do
        return ← ended (← (← IO.Process.spawn { cmd, args := args.toArray }).wait)
      -- Both processes inherit TARN_JOBS and contend for the same permits.
      -- A parent pool, when present, also bounds these two descendants.
      let slots := (← IO.getEnv "TARN_SLOTS").getD ".lake/slots"
      drop [stem ++ ".stable"]
      let result ← IO.Process.output {
        cmd, args := args.toArray
        env := #[("TARN_SLOTS", some slots), ("TARN_COMPARE_DRAWINGS", some "1")] }
      IO.print result.stdout
      IO.eprint result.stderr
      ended result.exitCode
    if args.contains "--frame-end" then return ← run 16777215
    run 65535
    -- Oversize measurements can exceed PUSH2 even after a region is shared.
    let hex := stem ++ ".hex"
    -- A scout can stop after writing just the size estimate.
    unless ← System.FilePath.pathExists hex do return
    let bytes := (← IO.FS.readFile hex).trimAscii.toString.length / 2
    if bytes + image.length + @IMMUTABLE_BYTES@ > 65535 then
      run 16777215
      -- Both offset trials would have to be invariant.
      if comparing then drop [stem ++ ".stable"]
  let strict := (← IO.getEnv "TARN_STRICT_TRIALS") == some "1"
  let (entry,graph,sites) ← timed "Lean export (lowerProgram)" fun _ =>
    IO.ofExcept (Tarn.Tx.DAG.lowerProgram _root_.@ENTRY@.ap)
  let source : Start := {entry, graph, sites}
  -- The optimizer prices shared code against the inline candidate under
  -- the requested objective. A region cannot precede an embedded image.
  let fast := args.contains "--fast"
  let small := (args.dropWhile (· != "--small"))[1]? == some "1"
  let build (start : Start) : IO (Option Nat) := do
    drop beside
    let find ← finder start
    let packedFile := "../out/Witness.packed"
    let satelliteFile := "../out/Witness.satellites"
    let artifacts := ["hex","lean","satellites","local","sites","rewrite","heads","plan","graph","ir","facts"].map
      ("../out/Witness." ++ ·)
    drop (artifacts.map (· ++ ".rejected"))
    let (under,a,skipped,frame,far) ← bestDrawing fast fun dir under last => do
      let file := dir ++ "/Witness.graph"
      let (a,skipped,frame) ← timed "Lean export (Witness.graph)" fun _ => do
        let (a,graph,skipped,sites) ← IO.ofExcept (Tarn.Tx.DAG.drawProgram start.entry start.graph start.sites under)
        if under.isEmpty then
          if let some reason := skipped then IO.println s!"  [draw] {reason}"
        let mut frame := []
        if @PACK@ && (packable% _root_.@ENTRY@) && image.isEmpty then
          if let some (base,copy) := a.remoteFrame then
            frame := ["--frame-end",toString base,"--frame-copy",toString copy]
        let graph := Tarn.Tx.DAG.runtimeGraph a graph
        IO.FS.withFile file .write fun h => do
          let out ← IO.setStdout (.ofHandle h)
          try
            graph.print
            if last then IO.println "PROC FINAL"
            for site in Tarn.Tx.DAG.effectSites graph do IO.println site.line
            for site in a.body.arrayProcedures a.nodes do
              for line in site.lines do IO.println line
              unless sites.isEmpty do turnAnchors site.top site.rest
            unless sites.isEmpty do
              let bodies := procedure_bodies% _root_.@ENTRY@
              for body in bodies, i in [0:bodies.length] do
                IO.println s!"PROC BODY {i} {body}"
              for site in sites do IO.println site.line
          finally discard <| IO.setStdout out
        return (a,skipped,frame)
      (← IO.getStdout).flush
      if last || scout.isEmpty || !under.isEmpty then
        optimize (["lean",file,dir,"Witness"] ++ args.drop 4 ++ frame)
        return (a,skipped,frame,false)
      return (a,skipped,frame,← oversized args scout optimize start find image.isEmpty)
    if far then return none
    drop ["../out/Witness.under"]
    if ← System.FilePath.pathExists satelliteFile then
      try
        timed "Lean witness (returning procedures)" fun _ =>
          Tarn.Tx.DAG.emitDrawn "Witness" "Witness" a skipped 0 "@NAMESPACE@" start.asks under (some 0)
        return some a.body.methods.length
      catch why =>
        -- Preserve the rejected frame and its numbering before fallback.
        for path in artifacts do
          if ← System.FilePath.pathExists path then
            IO.FS.writeFile (path ++ ".rejected") (← IO.FS.readFile path)
        let said ← refusal strict "the returning procedures" why
        IO.println s!"  [procedures] no deployment: {said}"
        optimize (args ++ frame ++ ["--unify","0"])
    if ← System.FilePath.pathExists packedFile then
      timed "Lean witness (flat frame)" fun _ =>
        Tarn.Tx.DAG.emitDrawn "Witness" "Witness" a skipped 0 "Verified.Flat" start.asks under (some 0) (flat := true)
      return some a.body.methods.length
    let emit := timed "Lean witness (emitEntry)" fun _ => Tarn.Tx.DAG.emitDrawn "Witness" "Witness" a skipped image.length "@NAMESPACE@" start.asks under (some @IMMUTABLE_BYTES@)
    let over := ((← IO.FS.readFile "../out/Witness.price").splitOn "\n").contains "over 1"
    let trial := small || over || a.body.methods.length ≥ 3
    let region (args : List String) := if !fast && image.isEmpty && trial then region strict args optimize start find else pure none
    if !fast && !image.isEmpty && (small || over) then
      IO.println "  [region] none: an embedded contract follows the code"
    let mut blocks ← region args
    -- Compare the region first. Only the selected deployable code needs
    -- a certificate. The caller reads the size before using the block count.
    if blocks.isNone && !(← System.FilePath.pathExists "../out/Witness.lean") then return none
    let mut args := args
    let mut done := false
    -- What the checker does not follow is left out: first the bodies for
    -- copies laid out in different ways, then all that is shared. The
    -- optimizer writes a file where it made such code.
    for (made,more,what) in [("unified",["--unify","0"],"without bodies for copies laid out in different ways"),
        ("sites",["--small","0","--fit","0","--max-regress","0"],"not used, this is the build for gas")] do
      if blocks.isSome || !(← System.FilePath.pathExists s!"../out/Witness.{made}") then continue
      let failed ← try emit; pure none catch why => pure (some why)
      let some why := failed | done := true
                               break
      let said ← refusal strict "the shared code" why
      IO.println s!"  [outline] {what}. The checker did not follow the shared code: {said}"
      (← IO.getStdout).flush
      optimize (args ++ more)
      if made == "unified" then args := args ++ more
      -- The region was compared with a code that is out now.
      blocks ← region args
      if blocks.isNone && !(← System.FilePath.pathExists "../out/Witness.lean") then return none
    unless done || blocks.isSome do emit
    let (steps,of) := Tarn.Tx.DAG.Asking.longest start.entry
    IO.println s!"  [proof] {steps} steps in the largest declaration that follows the source{(of.map fun id => ", of " ++ named (some id)).getD ""}"
    -- The entry that `tx_segments` checks: `Tidying.find`'s, or what `fuse`
    -- leaves. tarn compares the number with the names in Statements.
    return some (blocks.getD a.body.methods.length)
  let blocks ← match ← ordered cmd (args.drop 4) source with
    | none => build source
    | some start =>
      try build start catch why =>
        let said ← refusal strict "the order of the methods" why
        IO.println s!"  [dispatch] in the order of the source, the other one was not followed: {said}"
        build source
  if let some blocks := blocks then IO.println s!"blocks {blocks}"
