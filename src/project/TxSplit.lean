/- Cut the entry into a router and facets, lay each out with the command in
   the arguments and write the modules that prove them. It runs where the code
   is over the limit of a deployed code however much it shares.

   `tarn` says which methods leave (`facets.rs`). A facet lies at the address
   that CREATE2 gives its code, and that code reads the immutable words after
   the router's. So the router comes first with other addresses of the same
   length, then the facets, and then the router with theirs.

   A call of an account without code succeeds and does nothing. So the router
   is made by a constructor that asks each facet for the hash of its code before
   it does what the constructor of the source does. -/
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

open Lean Elab Term in
/-- The entry with the trie of the nodes of a source: what the reader read, which
    may be a definition that the entry of the source only names. -/
elab "read_of% " f:ident : term => do
  let name := (← realizeGlobalConstNoOverloadWithInfo f) ++ `read
  let .defnInfo d ← getConstInfo name | throwError "expected {name}"
  let read := if let .const c _ := d.value then c else name
  discard <| getConstInfo (read ++ `valid)
  return toExpr s!"_root_.{read}"

open Lean Meta in
/-- `body` and the definitions of the project that it uses, which the reader
    opens by themselves in the module that has them and nowhere else. -/
def opened (body : Name) : MetaM (List Name) := do
  let env ← getEnv
  let known := Tarn.Tx.accessors.getState env
  let mut (pending,seen,found) := ([body],({body} : NameSet),#[])
  while !pending.isEmpty do
    let c := pending.head!
    pending := pending.tail!
    let .defnInfo info ← getConstInfo c | continue
    let some i := env.getModuleIdxFor? c | continue
    if [`Init,`Std,`Lean,`Tarn].contains env.header.moduleNames[i.toNat]!.getRoot then continue
    if c.isInternalDetail || (← isInstance c) || (← isProjectionFn c) || (← isMatcher c) || isAuxRecursor env c || isNoConfusion env c ||
      info.type.getForallBody.isSort || (← isRecursiveDefinition c) then continue
    if isPrivateName c then throwError "the constructor of a contract with facets is read in another module, where the private {c} has no name"
    unless known.contains c do found := found.push c
    for d in info.value.getUsedConstants do
      unless seen.contains d do (seen,pending) := (seen.insert d,d :: pending)
  return found.toList

open Lean Meta Elab Term in
/-- The body that `tx_constructor` gave the constructor, what the reader has to
    open for it, the types of its arguments and that of its result. `none` if the
    project has no constructor. -/
elab "construct_of% " s:str : term => do
  if s.getString.isEmpty then return toExpr (none : Option (String × List String × List String × String))
  let name ← realizeGlobalConstNoOverloadWithInfo (mkIdent s.getString.toName)
  let wrong {α} : TermElabM α := throwError "the constructor {name} of a contract with facets has to come from tx_constructor"
  let .defnInfo d ← getConstInfo name | wrong
  -- `unpaid`, then each word, then the body and the deployment.
  let mut e := d.value.getLambdaBody
  unless e.isAppOfArity ``Tarn.Tx.Constructor.unpaid 1 do wrong
  e := e.appArg!
  while [``Tarn.Tx.Constructor.word,``Tarn.Tx.Constructor.addr,``Tarn.Tx.Constructor.flag].any (e.isAppOfArity · 3) do
    e := e.appArg!.getLambdaBody
  unless e.isAppOfArity ``Bind.bind 6 do wrong
  let .const body _ := (e.getArg! 4).getAppFn | wrong
  let (types,result) ← forallTelescope (← getConstInfo body).type fun xs r => do
    let types ← xs.toList.mapM fun x => do
      let t ← inferType x
      if ← isDefEq t (mkConst ``Tarn.U256) then return "Tarn.U256"
      if ← isDefEq t (mkConst ``Tarn.Address) then return "Tarn.Address"
      return "Bool"
    return (types,if ← isDefEq r.appArg! (mkConst ``Unit) then "Unit" else "(List Nat)")
  return toExpr (some (s!"_root_.{body}",(← opened body).map (s!"_root_.{·}"),types,result))

/-- That constructor with a test of each facet before its body. `pins` has the
    address of each and the hash of its code. -/
def guardText (space body : String) (opened types : List String) (result : String) (pins : List (Nat × Nat)) : String :=
  let args := types.mapIdx fun i t => (s!"a{i}",t)
  let tests := pins.map fun (at_,hash) =>
    s!"  codeHash {Split.address at_} >>= fun h =>\n  Tarn.Core.req (decide (h = {Split.hexOf 32 hash})) [] >>= fun _ =>\n"
  s!"namespace {space}\n\n/-- What the constructor of the source does, if each facet has its code. The\n    numbers are `EXTCODEHASH` of each address: `tarn audit` hashes the codes. -/\n" ++
  s!"def construct{String.join (args.map fun (a,t) => s!" ({a} : {t})")} : Tx {result} :=\n{String.join tests}  {" ".intercalate (body :: args.map (·.1))}\n\n" ++
  String.join (opened.map (s!"tx_inline {·}\n")) ++ s!"tx_constructor create := construct\n\nend {space}\n"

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

/-- Printing changes stdout, so finish each graph before starting workers. -/
def draw (name : String) (cut : Split.Cut) : IO Unit := do
  let graph ← IO.ofExcept (redraw cut.entry cut.graph)
  -- Only a router has a stable end. A marked facet keeps every turn.
  let graph := if name == "Witness" then runtimeGraph cut.entry.tidied.1 graph else graph
  IO.FS.withFile s!"../out/{name}.graph" .write fun h => do
    let out ← IO.setStdout (.ofHandle h)
    try graph.print finally discard <| IO.setStdout out
  (← IO.getStdout).flush

/-- Where the processes of a build keep the slots of their workers. -/
def slots := ".lake/slots"

/-- Run the optimizer on `name`. `jobs` is of the build: processes that run side
    by side share it through their slots (`slots.rs`), so the last of them has
    all. -/
def optimized (cmd : String) (options : List String) (name : String) (jobs : Nat) : IO IO.Process.Output :=
  IO.Process.output {cmd, args := #["lean",s!"../out/{name}.graph","../out",name] ++ options.toArray, env := #[("TARN_JOBS",some (toString jobs)),("TARN_SLOTS",some slots)]}

/-- Rebuild with the new constants. A schedule that no longer works or fits
    gives way to a fresh search before another cut is made. -/
def lay (cmd : String) (options : List String) (name : String) (room : Nat)
    (replay := false) (jobs := 1) : IO (List Nat) := do
  if replay then
    let out ← optimized cmd (options ++ ["--replay","1"]) name jobs
    if out.exitCode != 1 then
      ended out.exitCode s!", asked for {name}: {out.stderr}"
      let code ← codeOf name
      if code.length ≤ room then return code
  let out ← optimized cmd (options ++ ["--record","1"]) name jobs
  ended out.exitCode s!", asked for {name}: {out.stderr}"
  codeOf name

/-- Whether the optimizer refused a layout, which a crash of it is not. -/
def refused : IO.Error → Bool
  | .userError msg => msg.startsWith "the optimizer exited with 1,"
  | _ => false

/-- Whether the last router shares code, or is laid out for size to fit. -/
def tight : IO Bool := do
  let price := (← IO.FS.readFile "../out/Witness.price").splitOn "\n"
  return price.contains "over 1" || !price.contains "shared 0"

/-- A router that fits, with stand-ins for the addresses, and the schedule that
    its layout left for the address rounds. -/
structure Fits where
  takes : List (List Nat)
  size : Nat
  schedule : Option String

def scheduled : System.FilePath := "../out/Witness.schedule"

def Fits.now (takes : List (List Nat)) (size : Nat) : IO Fits := do
  return ⟨takes,size,← if ← scheduled.pathExists then some <$> IO.FS.readFile scheduled else pure none⟩

/-- Put its schedule back in place of one that a later layout left. -/
def Fits.restore (r : Fits) : IO Unit := do
  match r.schedule with
  | some text => IO.FS.writeFile scheduled text
  | none => if ← scheduled.pathExists then IO.FS.removeFile scheduled

/-- What a layout of a facet writes as `Facet<i>.<one of these>`, here and in the
    optimizer. -/
def facetFiles : List String :=
  ["graph","runtime.hex","hex","low","ir","facts","gas","plan","price","rewrite","sites","unified","under","schedule","lean"]

/-- Remove what the layouts of facets left, and no other file of `out/`. -/
def dropFacets : IO Unit := do
  for file in ← System.FilePath.readDir "../out" do
    let name :: rest := file.fileName.splitOn "." | continue
    -- The number as it is printed: `toNat?` takes `05` and `1_000` as well.
    let facet := (name.drop 5).toNat?.any fun i => name == s!"Facet{i}"
    if facet && facetFiles.contains (".".intercalate rest) then
      IO.FS.removeFile file.path

/-- The length of the code from a fresh search, or its bytes with nothing shared
    where a few layouts say that it is far over `limit` with everything shared
    (`scout.rs`). There is no code then. -/
def searched (cmd : String) (options : List String) (name : String) (limit jobs : Nat) : IO Nat := do
  let file := s!"../out/{name}.scout"
  let out ← optimized cmd (options ++ ["--scout",toString limit,"--record","1"]) name jobs
  ended out.exitCode s!", asked for {name}: {out.stderr}"
  unless ← System.FilePath.pathExists file do return (← codeOf name).length
  let said ← IO.FS.readFile file
  IO.FS.removeFile file
  let some [_,_,alone] := (said.trimAscii.toString.splitOn " ").mapM (·.toNat?) | throw (.userError s!"what the scout says is not read: {said}")
  return alone

/-- For the output, where a table has any. -/
def forks (t : Asking.Asks) : String :=
  let rec go : Asking.Asks → Nat
    | .miss => 0
    | .first _ rest => go rest
    | .fork _ low high => 1 + go low + go high
  match go t with
  | 0 => ""
  | 1 => ", with a fork"
  | n => s!", with {n} forks"

structure Facet where
  takes : List Nat
  asks : Asking.Asks
  cut : Split.Cut
  held : Split.Held
  code : List Nat
  runtime : List Nat
  address : Nat
  hash : Nat

/-- The router and its facets once each has the addresses of the others. -/
structure Placed where
  facets : Array Facet
  asks : Asking.Asks
  cut : Split.Cut
  routed : Split.Routed
  size : Nat

def run (args : List String) : IO Unit := do
  let cmd :: whole :: room :: limit :: jobs :: options := args | throw (.userError "expected the optimizer command, two sizes, a limit and a job count")
  let some jobs := jobs.toNat? | throw (.userError "a job count")
  unless 1 ≤ jobs && jobs ≤ 4 do throw (.userError "expected one to four facet jobs")
  let some limit := limit.toNat? | throw (.userError "a limit")
  let some room := room.toNat? | throw (.userError "a limit of the router")
  let some size := whole.toNat? | throw (.userError "a size")
  let (n,first) := table_of% _root_.@ENTRY@
  let image := embedded_image% _root_.@ENTRY@
  let form : Split.Form := ⟨(image_name% _root_.@ENTRY@).map ("_root_." ++ ·),words_of% _root_.@ENTRY@⟩
  let words := form.words.getD 0
  let read := read_of% _root_.@ENTRY@
  -- An optimizer that outlived a build that was stopped has slots of its own.
  if ← System.FilePath.pathExists slots then IO.FS.removeDirAll slots
  let (entry,graph) ← IO.ofExcept (lowerMany _root_.@ENTRY@.ap)
  let methods ← IO.ofExcept (Split.methods entry graph first n)
  let told := fun (m : Split.Known) => s!"{m.selector}:{m.steps}:{m.like}:{m.stays.getD ""}"
  let said := methods.map told
  -- The router has the image after its code, and a facet none.
  -- The router, image and immutable words together must fit EIP-170.
  let mine := options ++ ["--router","1","--zero-offset","65535"] ++ (if image.isEmpty then [] else ["--image",toString image.length])
  let small := options.filter (· != "--fit") != options
  let theirs := (if small then (options.takeWhile (· != "--fit")) ++ ["--fit",toString (limit-12)] ++ (options.dropWhile (· != "--fit")).drop 2
    else options) ++ ["--marked","1"]
  -- Stand-ins for the addresses, of twenty bytes like most of them.
  let stand (i : Nat) := 0x9f3c1b7ad25e8846f0137c9be45d2a6183cf57ae + i
  let falls ← IO.ofExcept (Split.fallback entry graph first n)
  let steps := max 1 ((methods.filter fun m => m.like == m.selector).map (·.steps)).sum
  -- In what order a table asks for these, each with the arm it shares.
  let route (forks : Bool) (arm : Split.Known → Option String) : IO Asking.Asks := do
    let said := (methods.zipIdx).filterMap fun (m,i) => (arm m).map fun a => s!"{i}:{m.selector}:{a}:{m.steps*size/steps}"
    let some t ← IO.ofExcept (Asking.Asks.read (← ask cmd (["__route",toString forks] ++ options ++ ["--"] ++ said)))
      | throw (.userError "no order")
    return t
  let router (to : List (Nat × List Nat)) := do
    let asks ← route (!falls) fun m => some (match to.findIdx? (·.2.contains m.selector) with
      | some i => s!"facet{i}"
      | none => toString m.like)
    let r ← IO.ofExcept (Split.router entry graph first n asks fun m => ((methods[m]?).bind fun m => to.find? (·.2.contains m.selector)).map (·.1))
    return (asks,r)
  -- The bytes of each method in the one code, which steps say little of where
  -- there is a loop.
  let laid := (← IO.FS.readFile "../out/Witness.price").splitOn "\n" |>.filterMap fun line => match line.splitOn " " with
    | ["size",id,bytes] => return (← id.toNat?,← bytes.toNat?)
    | _ => none
  let sized := methods.mapM fun m => (laid.lookup m.selector).map fun bytes => {m with steps := bytes}
  let known := (sized.getD methods).map told
  let plan (what : String) (said : List String) (gone : String) (size : Nat) : IO (List (List Nat)) := do
    let plan ← ask cmd ([what,whole,gone,toString size,toString room] ++ options ++ ["--"] ++ said)
    return (plan.splitOn "\n").map fun line => (line.splitOn " ").filterMap String.toNat?
  let count (takes : List (List Nat)) := (takes.map (·.length)).sum
  let without (takes : List (List Nat)) : IO Unit := do
    let (_,cut,_) ← router (takes.mapIdx fun i xs => (stand i,xs))
    draw "Witness" cut
  let full : IO Nat := return (← lay cmd mine "Witness" room false jobs).length
  -- One that cannot be laid out is as one that does not fit.
  let tried (size : IO Nat) : IO Nat := do
    try size catch why => if refused why then return room+1 else throw why
  let leave : IO Fits := do
    let mut (gone,size) := (0,size)
    for _ in [0:n+1] do
      let takes ← plan "__split" said (toString gone) size
      gone := count takes
      without takes
      -- Where a few layouts say that it is far too large, more methods leave
      -- with no full search. Else that one, since each facet has this length in
      -- its code: that of a trial would have them all laid out once more.
      size ← tried (searched cmd mine "Witness" (room+image.length) jobs)
      if size ≤ room then return ← Fits.now takes size
    throw (.userError "no router within the limit")
  let before ← leave
  -- Methods come back into the bytes that are left, but for a hundredth: the
  -- facets are not laid out yet. No method may share code to make room for one,
  -- so a router that shares any takes none back.
  let most := room - room / 100
  let shares ← tight
  let mut best := before
  let mut spare := if shares then 0 else most - before.size
  for _ in [0:3] do
    let fewer ← plan "__refill" known (",".intercalate (best.takes.flatten.map toString)) spare
    if count fewer == count best.takes then break
    without fewer
    let now ← tried full
    if now ≤ most && !(← tight) then
      best ← Fits.now fewer now
      spare := most - now
    else
      best.restore
      spare := spare / 2
  -- The router with the addresses of its facets, or why there is none.
  let settle (r : Fits) (back : Bool) : IO (Except String Placed) := do
    let mut (takes,size) := (r.takes,r.size)
    let mut facets : Array Facet := #[]
    -- The length of the router is in each facet, and so in its address.
    for _ in [0:4] do
      let base := size + image.length
      let previous := facets
      facets := #[]
      let mut todo := takes
      while !todo.isEmpty do
        let batch := (todo.take jobs).zipIdx facets.size
        let ready ← batch.mapM fun (xs,i) => do
          let asks ← route true fun m => if xs.contains m.selector then some (toString m.like) else none
          let (cut,held) ← IO.ofExcept (Split.facet entry graph first n asks base words)
          let name := s!"Facet{i}"
          draw name cut
          let replay := previous[i]?.any fun f => f.takes == xs
          return (name,asks,cut,held,replay)
        let tasks ← ready.mapM fun (name,_,_,_,replay) =>
          IO.asTask (lay cmd theirs name (limit-12) replay jobs) Task.Priority.dedicated
        -- Join even on failure. A split may reuse a later file name.
        let results ← tasks.mapM fun task => do pure (← IO.wait task)
        for (name,asks,cut,held,_) in ready, result in results do
          let xs :: rest := todo | break
          let code ← match result with
            | .ok code => pure code
            | .error why => throw why
          if limit < code.length + 12 then
            if xs.length < 2 then return .error s!"a facet of one method has {code.length} B, and a code may have {limit}"
            let xs := xs.mergeSort
            todo := xs.take (xs.length/2) :: xs.drop (xs.length/2) :: rest
            break
          unless Tarn.EVM.marks code 0 0 do return .error s!"no place for the marks of {name}"
          let runtime := Tarn.EVM.mark (code.length/256) (code.length%256) code 0 0
          IO.FS.writeFile s!"../out/{name}.runtime.hex" (hex runtime)
          let said ← ask cmd ["__create2",s!"../out/{name}.runtime.hex"]
          let [address,hash] := (said.splitOn " ").map fun x => (Tarn.Kernel.Gen.fromHex ((x.drop 2).toString.toLower)).foldl (256 * · + ·) 0
            | throw (.userError s!"an address and a hash: {said}")
          facets := facets.push {takes := held.takes, asks, cut, held, code, runtime, address, hash}
          todo := rest
      takes := facets.toList.map (·.takes)
      let (asks,cut,routed) ← router (facets.toList.map fun f => (f.address,f.takes))
      draw "Witness" cut
      let now := (← lay cmd mine "Witness" room true jobs).length
      if now == size then
        if room < size then return .error s!"the router has {size} B with the addresses of its facets, and may have {room}"
        if back && (← tight) then return .error "the router shares code with the addresses of its facets"
        return .ok {facets, asks, cut, routed, size}
      size := now
    return .error "the length of the router does not settle with the addresses of its facets"
  let settled (r : Fits) (back : Bool) : IO (Except String Placed) := do
    try settle r back catch why => if refused why then return .error (toString why) else throw why
  -- What came back may not cost a build that there is without it.
  let mut placed ← settled best (count best.takes < count before.takes)
  if let .error why := placed then
    if count best.takes < count before.takes then
      IO.println s!"  [facets] no method comes back into the router: {why}"
      dropFacets
      before.restore
      placed ← settled before false
  let ⟨facets,asks,cut,routed,size⟩ ← match placed with
    | .ok all => pure all
    | .error why => throw (.userError why)
  let gone := count (facets.toList.map (·.takes))
  let base := size + image.length
  let to := facets.toList.map fun f => (f.address,f.takes)
  IO.ofExcept (cut.routes routed entry to)
  let opens := "open Tarn hiding dispatch\nopen Tarn.Tx Tarn.Tx.DAG\nopen Tarn.EVM (Runs RunsBundle)\n\n"
  let plain (what : String) (imports : List String) :=
    s!"/- Generated by tarn build. Do not edit.\n   {what} -/\n" ++ String.join (imports.map fun x => s!"import {x}\n")
  let head (what : String) (imports : List String) := plain what imports ++ opens
  let ns := pre ++ "Router"
  let copied := (← IO.FS.readFile "../out/Witness.graph").contains "effect ZeroWords "
  let fixed := if copied then some (32*words,Split.runtimeText "@NAMESPACE@" (ns ++ ".source.read") cut.entry none (32*words)) else none
  emitEntry "Witness" "Witness" cut.entry image.length "@NAMESPACE@" (fixed := fixed)
  IO.FS.writeFile "../out/Router.lean" (head "What the router does, in the terms of the reader." ["Main","Tarn.Tx.Split"] ++
    Split.sourceText ns cut form)
  let runs ← if !copied then pure (Split.runsText ns "@NAMESPACE@" cut) else do
    let witness ← IO.FS.readFile "../out/Witness.lean"
    IO.FS.writeFile "../out/Witness.lean" (s!"import {ns}\n" ++ witness)
    let front := "@NAMESPACE@.code" ++ (form.image.map (" ++ " ++ ·)).getD ""
    let own := if form.words.isSome then s!" (own : cd.chain.codeAt (cd.self % 2^160) = {front} ++ data)" else ""
    let args := if form.words.isSome then s!"(data : List Nat) (size : data.length = 32*{words}) " else ""
    let whole := if form.words.isSome then front ++ " ++ data" else front
    let rule := match form with
      | ⟨none,none⟩ => "verified" | ⟨none,some _⟩ => "verifiedData"
      | ⟨some _,none⟩ => "verifiedImage" | ⟨some _,some _⟩ => "verifiedBoth"
    let apply := if form.words.isSome then "data size cd pre own" else "cd pre"
    pure <| s!"namespace {ns}\nset_option maxRecDepth 131072\ntheorem bytecode {args}(cd : TxCall) (pre : Own){own} : Tarn.EVM.Runs cd pre ({whole}) (source cd pre) :=\n" ++
      s!"  Runtime.{rule} source.stdCore @NAMESPACE@.runtimeChecked (by decide +kernel) {apply}\nend {ns}\n"
  let proof := if copied then "Tarn.Tx.RuntimeImage" else "Tarn.Tx.Segments"
  IO.FS.writeFile "../out/RouterRuns.lean" (head "That the code of the router does what the router does." [ns,"@WITNESS@",proof] ++ runs)
  for f in facets, i in [0:facets.size] do
    let name := s!"Facet{i}"
    IO.ofExcept (f.cut.serves f.held entry first base words)
    emitEntry name name f.cut.entry 0 (pre ++ name)
    let witness := (← IO.FS.readFile s!"../out/{name}.lean").splitOn "\n" |>.filter (!·.startsWith "import ") |> "\n".intercalate
    -- Three modules, so that no process has two of the large proofs in memory.
    IO.FS.writeFile s!"../out/{name}Code.lean" (head "A facet: what it does, and its code." ["Main","Tarn.Tx.Split"] ++
      Split.sourceText (pre ++ name) f.cut ⟨none,none⟩ ++ witness ++ "\n")
    IO.FS.writeFile s!"../out/{name}Runs.lean" (head "That the code of a facet does what the facet does." [s!"{pre}{name}Code","Tarn.Tx.Segments"] ++
      Split.runsText (pre ++ name) (pre ++ name) f.cut)
    IO.FS.writeFile s!"../out/{name}.lean" (head "That a facet takes its methods from the router." ["Main",s!"{pre}{name}Runs","Tarn.Tx.Split"] ++
      s!"namespace {pre ++ name}\n" ++
      Split.takesText f.cut f.held source read first (form.image.getD "[]") base words f.code f.runtime ++ s!"/-- Where the router looks for it. -/\ndef address : Nat := {Split.address f.address}\nend {pre ++ name}\n")
    IO.println s!"  [facets] {name} at {Split.address f.address}, {f.runtime.length} B{forks f.asks}: {", ".intercalate (f.takes.map fun s => Split.hexOf 4 s)}"
  -- One module with nothing in it but imports: an audit replays each of the
  -- others in a process of its own, which takes all below its name along.
  let made := construct_of% "@CREATE@"
  IO.FS.writeFile "../out/Bundled.lean" (plain "All of the router and its facets."
    (s!"{pre}Theorem" :: if made.isSome then [s!"{pre}Constructor"] else []))
  IO.FS.writeFile "../out/Theorem.lean" (head "That the router and its facets do what the source says."
      (["Main",pre ++ "RouterRuns"] ++ (List.range facets.size).map (s!"{pre}Facet{·}")) ++
    Split.bundleText "@SPACE@" "@NAMESPACE@" cut routed source read form base (facets.toList.mapIdx fun i f => (s!"{pre}Facet{i}",f.address,f.takes)))
  if let some (body,opened,types,result) := made then
    IO.FS.writeFile "../out/Constructor.lean" (plain "The constructor of the router, which wants each facet to be there first." ["Main","Tarn.Tx.Constructor"] ++
      "open Tarn.Tx\n\n" ++ guardText "@SPACE@" body opened types result (facets.toList.map fun f => (f.address,f.hash)))
  IO.println s!"  [facets] the router, {size} B: {n - gone} of {n} methods{forks asks}"
  for f in facets, i in [0:facets.size] do
    IO.FS.writeFile s!"../out/Facet{i}.hex" (hex f.runtime)
    IO.FS.removeFile s!"../out/Facet{i}.runtime.hex"
    IO.println s!"facet {Split.address f.address} Facet{i}.hex {" ".intercalate (f.takes.map (Split.hexOf 4))}"

end Tarn.Tx.DAG.Splits

def main := Tarn.Tx.DAG.Splits.run
