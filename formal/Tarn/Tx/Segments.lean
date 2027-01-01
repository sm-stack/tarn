/- Proves a project from the blocks of its witness: that they are the entry,
   and of each that the code does what its body says and goes on as its exit
   does. -/
import Tarn.Tx.Reader
import Tarn.Tx.TidyProof
import Tarn.Tx.Flat
import Tarn.Tx.PathPlan
import Tarn.Tx.Follows
import Tarn.Tx.Regional
import Tarn.Tx.ArrayParts
import Tarn.Tx.Following
import Tarn.Tx.Resume
import Tarn.Tx.OrderedText
import Lean

namespace Tarn.Tx.DAG
open Lean Elab
open Command hiding elabCommand
-- A declaration that a module imported has made is not made again.
open Resume renaming run → elabCommand

section
open Tarn.Kernel

/-- Specialize the checker once, when compiling this module. Follow only
    definitions that can access the lists. In particular, follow the
    recursive worker of Grow.check, not just the first stride. Keep
    sequential scans (including jump destination checks) unchanged.
    Replay.same below checks the entire substitution by kernel reduction. -/
private partial def specializeFlat (g w l code c n low ids read : Expr) : MetaM Expr := do
  let env ← getEnv
  let cache ← IO.mkRef ({} : NameMap Bool)
  let roots := [``bare,``Witness.graph,``Witness.atN,``suffixAt,``index]
  let rec reaches (name : Name) : CoreM Bool := do
    if let some b := (← cache.get).find? name then return b
    if name == ``List.length || roots.contains name then return true
    unless (`Tarn.Tx).isPrefixOf (privateToUserName name) do return false
    let some (.defnInfo d) := env.find? name | return false
    cache.modify (·.insert name false)
    let hit ← d.value.getUsedConstants.anyM reaches
    cache.modify (·.insert name hit)
    return hit
  let lowList := mkApp (mkConst ``Witness.low) w
  let mapping := mkApp (mkConst ``Witness.ids) w
  Core.transform (mkApp4 (mkConst ``Replay.original) g w l code) (pre := fun e => do
    let .const name us := e.getAppFn | return .continue
    unless ← reaches name do return .continue
    let a := e.getAppArgs
    if name == ``List.length then
      if a[1]? == some g then return .done n
      if a[1]? == some lowList then return .done (mkApp (mkConst ``Graph.size) low)
      return .continue
    if name == ``bare && a[0]? == some g then return .done c
    if name == ``bare && a[0]? == some lowList then return .done (mkApp (mkConst ``Graph.bare) low)
    if name == ``Witness.graph && a[0]? == some w then return .done low
    if name == ``Witness.atN && a[0]? == some w then return .visit (mkAppN (mkApp (mkConst ``mw) ids) (a.extract 1 a.size))
    if name == ``suffixAt && a[0]? == some code then return .visit (mkAppN read (a.extract 1 a.size))
    if name == ``index && a[1]? == some mapping then return .done ids
    if roots.contains name then
      throwError "unhandled index {e}"
    let d ← getConstInfo name
    return .visit ((d.instantiateValueLevelParams! us).beta a))

noncomputable def Replay.cached :
    Nodes → Witness → Layout → List Nat → Ctx → Nat → Graph → Trie Nat → Suffix → Replay := by
  run_tac
    let goal ← Tactic.getMainGoal
    Meta.forallTelescope (← goal.getType) fun xs _ => do
      let #[g,w,l,code,c,n,low,ids,read] := xs | failure
      goal.assign (← Meta.mkLambdaFVars xs (← specializeFlat g w l code c n low ids read))

kernel_rfl Replay.same : ∀ (g : Nodes) (w : Witness) (l : Layout) (code : List Nat),
  Replay.cached g w l code (bare g) g.length w.graph (index w.ids) (suffixAt code) = Replay.original g w l code

section
variable {g : Nodes} {w : Witness} {l : Layout} {code : List Nat} {src low : Graph} {ids : Trie Nat}
  {read : Suffix} {base : Nat} {up : Stand} {turn : Option Turn} {p : Grow} {x : Stage}

theorem Indexed.replay (v : Indexed g w src low ids) (bytes : read = suffixAt code) :
    Replay.cached g w l code src.bare src.size low ids read = Replay.original g w l code := by
  rw [bytes, ← v.source, ← v.size, ← v.lower, ← v.mapping, Replay.same]

theorem Indexed.opens {f fs s} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : (Replay.cached g w l code src.bare src.size low ids read).start f fs s x = true) :
    DAG.opens g w f fs s x = true := by
  rw [v.replay bytes] at h
  exact h

variable {finish : Replay → List Nat → Stop → Nat → CState → Bool}

theorem Indexed.whole (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : let r := Replay.cached g w l code src.bare src.size low ids read
         r.whole base (finish r) up turn p x = true) :
    grows g w l code base (finish (Replay.original g w l code)) up turn p x = true := by
  rw [v.replay bytes] at h
  exact h

theorem Indexed.strides {d y} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : let r := Replay.cached g w l code src.bare src.size low ids read
         r.step base (finish r) up turn d p x = some y) :
    p.strides g w l code base (finish (Replay.original g w l code)) up turn d x = some y := by
  rw [v.replay bytes] at h
  exact h

theorem Indexed.walks {ds y} (v : Indexed g w src low ids) (bytes : read = suffixAt code)
    (h : let r := Replay.cached g w l code src.bare src.size low ids read
         r.walk base (finish r) up turn ds p x = some y) :
    p.walks g w l code base (finish (Replay.original g w l code)) up turn ds x = some y := by
  rw [v.replay bytes] at h
  rw [← Replay.walk_eq]
  exact h
end

end

-- The proof closure does not import the text encoder.
example (p : Precompile) : p.callAddress = p.addr := by cases p <;> rfl

theorem segmented {a : Entry} {bound} {src code m} (eq : src = a.run) (does : Does code m bound a) (size : m = 0)
    (suffix : FitsData bound 0) (cd pre) : Runs cd pre code (src cd pre) := by
  subst src
  have run := does.runs [] [] size.symm suffix cd pre
  rwa [List.append_nil,List.append_nil] at run

/-- With immutable words after the code. The account's own code is what
    the source reads them from. -/
theorem segmentedData {a : Entry} {bound} {src code m n} (eq : src = a.runData n) (does : Does code m bound a) (size : m = 0)
    (suffix : FitsData bound (32*n)) (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data) :
    Runs cd pre (code ++ data) (src cd pre) := by
  subst src
  have run := does.runs [] data size.symm (words.symm ▸ suffix) cd pre
  unfold Entry.runData
  rwa [ownData_eq words own]

/-- With the image that the entry's creations run after the code. -/
theorem segmentedImage {a : Entry} {bound} {src code m image} (eq : src = a.runWith image []) (does : Does code m bound a)
    (size : image.length = m) (suffix : FitsData bound 0) (cd pre) : Runs cd pre (code ++ image) (src cd pre) := by
  subst src
  have run := does.runs image [] size suffix cd pre
  rwa [List.append_nil] at run

/-- With both: the image and then the immutable words. -/
theorem segmentedBoth {a : Entry} {bound} {src code m image n} (eq : src = a.runBoth image n) (does : Does code m bound a)
    (size : image.length = m) (suffix : FitsData bound (32*n)) (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ image ++ data) :
    Runs cd pre (code ++ image ++ data) (src cd pre) := by
  subst src
  have run := does.runs image data size (words.symm ▸ suffix) cd pre
  unfold Entry.runBoth
  rwa [ownData_eq words own,List.append_assoc]

deriving instance ToExpr for Instr
deriving instance ToExpr for Kernel.Ctx
deriving instance ToExpr for Match
deriving instance ToExpr for Kernel.Tag
deriving instance ToExpr for Kernel.Form
deriving instance ToExpr for Kernel.Eqn
deriving instance ToExpr for Kernel.Lin
deriving instance ToExpr for Kernel.Fact
deriving instance ToExpr for Kernel.Entry
deriving instance ToExpr for Graph
deriving instance ToExpr for Tries
deriving instance ToExpr for Kernel.Place
deriving instance ToExpr for Kernel.Seg
deriving instance ToExpr for Kernel.CState
deriving instance ToExpr, DecidableEq for Span
deriving instance ToExpr for Room
deriving instance ToExpr for Stop
deriving instance ToExpr for Stand
deriving instance ToExpr, DecidableEq for Turn
deriving instance ToExpr for Stage
deriving instance ToExpr for Exit
deriving instance ToExpr for Block
deriving instance ToExpr for Info

initialize registerTraceClass `Tarn.segments

register_option tarn.parts : Nat := {
  defValue := 0
  descr := "check an entry of any size as a large one, in parts of this many instructions and without code, to test that path"
}

open Obligation

/-- What `tarn.parts` asks for, if it is set. -/
private def forced : CommandElabM (Option Nat) := do
  let n := tarn.parts.get (← getOptions)
  return if n == 0 then none else some n

/-- Define `id : type` as `x`, written out. `run` compiles it too, for the
    files that evaluate it. No proof does, and one too deep for the compiler
    stays without code: `trace.Tarn.segments` says why. Returns whether it
    has some. -/
private def addLiteral (id : Ident) (type : Expr) (x : Thunk Expr) (run := false) : CommandElabM Bool := do
  let name := (← getCurrNamespace) ++ id.getId
  if (← getEnv).contains name then return !isNoncomputable (← getEnv) name
  let value := ShareCommon.shareCommon x.get
  let decl := .defnDecl {name, levelParams := [], type, value, hints := .regular 0, safety := .safe}
  liftTermElabM <| addDecl decl
  unless run && (← forced).isNone do
    modifyEnv (addNoncomputable · name)
    return false
  try
    liftTermElabM <| compileDecl decl
    return true
  catch e =>
    trace[Tarn.segments] "{name} has no code: {e.toMessageData}"
    modifyEnv (addNoncomputable · name)
    return false

/-- The flows that `alongside` splits `p` into. -/
private def Flow.split : Flow → List Flow
  | .choose _ p q => p :: q.split
  | p => [p]

/-- Cut `sizes` into runs of about a `portion`: the length of each. -/
private def portions (sizes : List Nat) (portion := portion) : List Nat :=
  let rec go : List Nat → Nat → Nat → List Nat
    | [],n,_ => cond (n == 0) [] [n]
    | x::xs,n,sum => if n != 0 && sum + x > portion then n :: go xs 1 x else go xs (n+1) (sum+x)
  go sizes 0 0

/-- An entry of more nodes than a `stretch` is checked in smaller parts, so
    that no declaration holds much more than another. -/
private def Entry.large (a : Entry) : CommandElabM Bool :=
  return stretch < a.nodes.length || (← forced).isSome

/-- The entry that is checked in place of another. -/
structure CheckedEntry where
  name : Ident
  /-- The theorem that it runs as the other does. -/
  same : Ident
  /-- What `name` stands for. A large one is never evaluated by its name. -/
  value : Entry
  /-- Whether `name` has code. -/
  runs : Bool
  /-- Its nodes as a trie and that it holds them, for a large one. -/
  graph : Option (Name × Name) := none

/-- Keep the two graph traversals independent, even for one large buffer.
    Only the join needs to know how the slices fit together. -/
private def checkWords (base : Name) (c : Term) (size : Nat) : CommandElabM Term := do
  let mut h : Term ← `((rfl : allWords $c 0 = true))
  for lo in [0:size:stretch] do
    let count := min stretch (size-lo)
    let test := mkIdent (base.appendIndexAfter lo)
    Resume.obligation .words count (← `(theorem $test :
      BufferMatch.wordRange $c $(quote lo) $(quote count) = true := by decide +kernel))
    h ← `(BufferMatch.words_next (lo := $(quote lo)) (n := $(quote count)) $test $h)
  return h

/-- The entry that is checked in place of `read`, and that it runs as `read`
    does. `fused` is what `fuse` leaves. `tidied` is the simpler one that is
    compared with it, where there is one. For a region, `value`
    is what `read` stands for, which has no code then, and `forms` are the
    addresses of `Tidying.find` that keep their bits. The buffers of
    `tidied` start at `under` or higher. -/
def addEntry (read : Ident) (value : Option Entry := none) (forms under : List Nat := []) : CommandElabM CheckedEntry := do
  let (fused,fuses) := (mkIdent `fused,mkIdent `fuses)
  let source ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo read
  let a ← match value with
    | some a => pure a
    | none => liftTermElabM <| Read.entryValue source
  let body := a.fuse.body
  let runs ← addLiteral fused (mkConst ``Entry)
    (mkApp2 (mkConst ``Entry.mk) (mkApp (mkConst ``Entry.nodes) (mkConst source)) (toExpr body))
    (run := value.isNone && !isNoncomputable (← getEnv) source)
  -- The reader has checked the trie of a large entry already.
  let env ← getEnv
  let origin := match env.find? source with
    | some (.defnInfo {value := .const c _, ..}) => c
    | _ => source
  let known := (← a.large) && env.contains (origin ++ `graph) && (env.contains (origin ++ `valid) || (← Resume.fanout))
  let valid := mkCIdent (origin ++ `valid)
  let names := mkIdent `program.entry.fusedNamed0
  if known then
    elabCommand (← `(theorem $names : named 0 ($read).nodes = true := by decide +kernel))
    let fuseCheck := mkIdent `program.entry.fuseCheck0
    Resume.obligation .graph a.nodes.length (← `(theorem $fuseCheck :
      ($fused).body = fusedBody $(mkCIdent (origin ++ `graph)) ($read).body := by decide +kernel))
    Resume.glue (← `(theorem $fuses : ($fused).Same $read :=
      fused_with (p := ($fused).body) $valid $names $fuseCheck))
  else
    elabCommand (← `(theorem $fuses : ($fused).Same $read :=
      fused_same (fuse_of_body (p := ($fused).body) (by decide +kernel))))
  let .ok r := Tidying.find a forms under | return ⟨fused,fuses,⟨a.nodes,body⟩,runs,if known then some (origin ++ `graph,origin ++ `valid) else none⟩
  let (tidied,tidies,tidy) := (mkIdent `tidied,mkIdent `tidies,mkIdent `tidy)
  let runs ← addLiteral tidied (mkConst ``Entry) (toExpr r.entry) (run := true)
  let entry : CheckedEntry := {name := tidied, same := tidies, value := r.entry, runs}
  discard <| addLiteral tidy (mkConst ``Tidy) (toExpr r.tidy) (run := true)
  let here ← getCurrNamespace
  if known then
    let (graph',valid') := (mkIdent `tidiedGraph,mkIdent `program.entry.tidiedValid0)
    let nodes := r.entry.nodes
    discard <| addLiteral graph' (mkConst ``Graph) (toExpr (Graph.mk (index nodes) nodes.length))
    Resume.valid `program.entry.tidiedValid0 (mkApp (mkConst ``Entry.nodes) (mkConst (here ++ `tidied)))
      (mkConst (here ++ `tidiedGraph)) nodes.length
    let both := mkIdent `tidyMatch
    let m := r.tidy.paired a r.entry
    let ctx (x : Name) := mkApp (mkConst ``Graph.bare) (mkConst x)
    discard <| addLiteral both (mkConst ``Match)
      (mkApp4 (mkConst ``Match.mk) (ctx (origin ++ `graph)) (ctx (here ++ `tidiedGraph)) (toExpr m.to) (toExpr m.bits))
    let proof ← followed both tidy fused tidied m r.tidy ⟨a.nodes,body⟩ r.entry ((← forced).getD portion)
    let fits := mkIdent `tidyFits
    let fitCheck := mkIdent `program.entry.fitCheck0
    if body.buffered then
      let namedCheck := mkIdent `program.entry.tidiedNamed0
      Resume.obligation .graph nodes.length (← `(theorem $namedCheck :
        named 0 ($tidied).nodes = true := by decide +kernel))
      let left ← checkWords `program.entry.fusedWords (← `(($both).a)) a.nodes.length
      let right ← checkWords `program.entry.tidiedWords (← `(($both).b)) nodes.length
      Resume.glue (← `(theorem $fitCheck :
        (named 0 ($tidied).nodes && ($both).worded ($fused).body) = true :=
        Bool.and_eq_true_iff.mpr ⟨$namedCheck, BufferMatch.worded_of (m := $both) (a := ($fused).body) $left $right⟩))
    else
      Resume.obligation .graph nodes.length (← `(theorem $fitCheck :
        (named 0 ($tidied).nodes && ($both).worded ($fused).body) = true := by decide +kernel))
    Resume.glue (← `(theorem $fits : ($both).fits $fused $tidied = true :=
      fits_of (a := $fused) (b := $tidied) $valid $valid' $names $fitCheck))
    Resume.glue (← `(theorem $tidies : ($tidied).Same $read := fun image args =>
      (same_follow (a := $fused) (b := $tidied) $both $tidy $fits $proof image args).trans ($fuses image args)))
    return {entry with graph := some (here ++ `tidiedGraph,here ++ `program.entry.tidiedValid0)}
  let groups := portions (r.entry.body.split.map Flow.steps)
  if groups.length ≤ 1 then
    let test := mkIdent `program.entry.tidyCheck0
    elabCommand (← `(theorem $test : tidyOk $fused $tidied $tidy = true := by decide +kernel))
    Resume.glue (← `(theorem $tidies : ($tidied).Same $read := tidy_same $fuses $test))
    return entry
  -- An arm of the table at a time, from the last on.
  let both := mkIdent `tidyMatch
  discard <| addLiteral both (mkConst ``Match) (toExpr (r.tidy.paired a r.entry))
  let mut lo := groups.sum
  let mut proof : Option Term := none
  for n in groups.reverse, i in [0:groups.length] do
    lo := lo - n
    let name := mkIdent (`program.entry ++ .mkSimple s!"tidyCheck{groups.length - 1 - i}")
    match proof with
    | none => elabCommand (← `(theorem $name : ((($both).arms $tidy $fused $tidied).drop $(quote lo)).all id = true := by decide +kernel))
              proof := some name
    | some p => elabCommand (← `(theorem $name : (((($both).arms $tidy $fused $tidied).drop $(quote lo)).take $(quote n)).all id = true := by
                  decide +kernel))
                proof := some (← `(all_drop (lo := $(quote lo)) $(quote n) $name $p))
  let fits := mkIdent `tidyFits
  elabCommand (← `(theorem $fits : ($both).fits $fused $tidied = true := by decide +kernel))
  Resume.glue (← `(theorem $tidies : ($tidied).Same $read := fun image args =>
    (same_of $both $tidy $fits $(proof.get!) image args).trans ($fuses image args)))
  return entry

/-- `addEntry` for a witness with a region. -/
private def addRegion (read : Name) (source : Entry) (r : Sharing.Regions) : CommandElabM (CheckedEntry × Option Sharing.Split) := do
  let limit := (← forced).getD portion
  let joined ← Sharing.addJoined read source r limit
  let a ← addEntry (mkIdent (`_root_ ++ joined.name)) (some joined.value) r.forms r.under
  let here ← getCurrNamespace
  let (b,split) ← Sharing.addShared read joined ⟨here ++ a.name.getId,a.value,some a.same⟩ r limit
  return (⟨mkIdent b.name,mkIdent `sharedSame,b.value,false,some (b.name ++ `graph,b.name ++ `valid)⟩,some split)

/-- `addEntry` for a constructor: the entry and the theorem. -/
def addFused (read : Ident) : CommandElabM (Ident × Ident) := do
  let entry ← addEntry read
  return (entry.name,entry.same)

/-- The simpler entry alone: `tidied`, or `fused`, with why it runs the same. -/
elab "tx_tidied " read:ident : command => discard (addFused read)

-- Tables contains an elaborator action. Neither it nor Shared needs
-- generated equality or size theorems about that action.
set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure Tables where
  src : Term
  low : Term
  ids : Term
  valid : Ident
  wide : Bool
  checks : CommandElabM Unit
  certificate : Command

/-- Check the two index equations once, in their own graph jobs. Append
    them after the path jobs in Data so they do not renumber the paths.
    The join needs the certificate before it replays any projections. -/
private def withTables {α} (tables : Option Tables) (body : Option Tables → CommandElabM α) :
    CommandElabM α := do
  let some t := tables | return ← body none
  let data ← Resume.fanout
  unless data do t.checks
  -- In Data, record the join command before any kernel_part projections.
  -- Sibling order remains independent: index checks still follow path checks.
  Resume.glue t.certificate
  let result ← body tables
  if data then t.checks
  return result

/-- Each procedure has its own graph, witness and bounded upper checks.
    A shared entry can reuse the graph certified during tidying. -/
private def addUpper (owner : Name) (src : Term) (nodes : Nodes) (w : Ident) (witness : Witness)
    (graph : Option (Name × Name) := none) : CommandElabM (Option Tables) := do
  let label (n : Name) := if owner == `program.entry then n else owner ++ n
  let upperProof := mkIdent (label `upperCheck)
  let t := witness.tries nodes
  let facts := witness.facts.length
  let nodes := t.src.size
  if max nodes facts ≤ stretch && (← forced).isNone then
    Resume.obligation .nodes nodes (← `(theorem $upperProof : Valid $src $w := upper_ok (by decide +kernel)))
    return none
  let tries := mkIdent (label `tries)
  let literal := toExpr t
  discard <| addLiteral tries (mkConst ``Tries) <| match graph with
    | some (x,_) => mkAppN literal.getAppFn (literal.getAppArgs.set! 0 (mkConst x))
    | none => literal
  let whole (kind : Name) (what : Term) (size : Nat) (stretch := stretch) : CommandElabM Term := do
    let mut proof : Option Term := none
    for i in [0:(size + stretch - 1) / stretch] do
      let name := mkIdent (owner ++ .mkSimple s!"{kind}Check{i}")
      let lo := i*stretch
      let n := min stretch (size-lo)
      let proofTerm ← if kind == `facts then `(wordFacts_ok (by decide +kernel)) else `(by decide +kernel)
      Resume.obligation (if kind == `facts then .facts else .nodes) n (← `(theorem $name :
        ($what).ok $tries $w $(quote lo) $(quote n) = true := $proofTerm))
      proof := some (← match proof with
        | none => `($name)
        | some p => `(Stretch.join (lo := 0) (m := $(quote lo)) (n := $(quote n)) _ $p $name))
    return proof.getD (← `(rfl))
  let rewrite ← whole `rewrite (← `(Stretch.rewrite)) nodes
  let ofFacts ← whole `facts (← `(Stretch.facts)) facts factStretch
  let paired ← whole `pairs (← `(Stretch.pairs $(quote facts))) nodes
  let holds (name : Name) (xs : Expr) (field : Name) (size : Nat) : CommandElabM Term := do
    let here ← getCurrNamespace
    Resume.valid name xs (mkApp (mkConst field) (mkConst (here ++ tries.getId))) size
    return mkIdent name
  -- An extracted procedure has its own source graph. Check its trie in
  -- bounded stretches just like the middle and lowered graphs.
  let given ← match graph with
    | some (_,valid) => `($(mkCIdent valid))
    | none => do
      let xs ← liftTermElabM do
        instantiateMVars (← Term.elabTerm src (some (mkConst ``Nodes)))
      holds (owner ++ `srcGraph0) xs ``Tries.src t.src.size
  let witness := mkConst (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w)
  let middle ← holds (owner ++ `midGraph0) (mkApp (mkConst ``Witness.mid) witness) ``Tries.mid t.mid.size
  let lower ← holds (owner ++ `lowGraph0) (mkApp (mkConst ``Witness.low) witness) ``Tries.low t.low.size
  let ids := mkIdent (owner ++ `idsIndex0)
  elabCommand (← `(kernel_rfl $ids : index ($w).ids = ($tries).ids))
  Resume.glue (← `(theorem $upperProof : Valid $src $w :=
    valid_of $tries (n := $(quote nodes)) (m := $(quote facts)) (by decide +kernel) $given $middle $lower $ids
      $rewrite $ofFacts $paired))
  let source ← match graph with
    | some (x,_) => `($(mkCIdent x))
    | none => `(($tries).src)
  let low ← `(($tries).low)
  let mapping ← `(($tries).ids)
  let valid := mkIdent (owner ++ `indices)
  let srcEq := mkIdent (owner ++ `srcIndex0)
  let lowEq := mkIdent (owner ++ `lowIndex0)
  let checks : CommandElabM Unit := do
    Resume.obligation .graph nodes (← `(kernel_rfl $srcEq : index $src = ($source).nodes))
    Resume.obligation .graph t.low.size (← `(kernel_rfl $lowEq : index ($w).low = ($low).nodes))
  let certificate ← `(theorem $valid : Indexed $src $w $source $low $mapping :=
      ⟨bare_of_index $given $srcEq, Graph.size_of_valid $given, graph_of_index $lower $lowEq, $ids⟩)
  return some ⟨source,low,mapping,valid,nodes > Obligation.wideBuffer,checks,certificate⟩

-- These bytes only guide discovery. Page.check always refers to
-- the declared lists, so a stale proposal cannot certify other code.
initialize images : SimplePersistentEnvExtension (Name × String) (Array (Name × String)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

/-- Materialize long images directly as lists. Reducing one large
    bytesOf keeps every successive quotient in the kernel cache, even
    when a shard checks only a single reference near the end. -/
elab "tx_image " image:ident hex:str : command => Read.withRoom (serial := true) do
  let text := hex.getString
  unless text.length % 2 == 0 && text.toList.all (fun c =>
      c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) do
    throwErrorAt hex "expected complete hexadecimal bytes"
  let bytes := (Kernel.OrderedText.fromHex text.toLower).toArray
  let name := (← getCurrNamespace) ++ image.getId
  let type := toTypeExpr (List Nat)
  let mut tail := toExpr ([] : List Nat)
  for i in (List.range (max 1 ((bytes.size+255)/256))).reverse do
    let part := if i == 0 then name else name ++ Name.mkSimple s!"chunk{i}"
    let value := (bytes.extract (256*i) (256*i+256)).foldr (fun b t =>
      mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit b) t) tail
    let decl := Declaration.defnDecl {name := part,levelParams := [],type,value,hints := .regular 0,safety := .safe}
    liftTermElabM <| addDecl decl
    modifyEnv (addNoncomputable · part)
    tail := mkConst part
  modifyEnv fun env => images.addEntry env (name,text.toLower)

/-- The bytes of a code. -/
private def evalBytes (code : Ident) : CommandElabM (List Nat) := do
  let resolved ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo code
  if let some (_,hex) := (images.getState (← getEnv)).find? (·.1 == resolved) then
    return Kernel.OrderedText.fromHex hex
  liftTermElabM do unsafe Term.evalTerm (List Nat) (toTypeExpr (List Nat)) code

-- Quote each page by reference to its existing list tail. Expanding
-- these lists into the trie would duplicate the remainder of the code.
private structure PageRef where
  name : Name

private instance : ToExpr PageRef where
  toTypeExpr := toTypeExpr (List Nat)
  toExpr p := mkConst p.name

/-- `codeList`, the bytes of `code` written out, and `codeListed`, that they
    are the same. A constant has 256 of them, since the kernel goes down
    a long list by recursion. -/
private def addBytes (code : Ident) (owner := Name.anonymous) : CommandElabM Ident := do
  let bytes ← evalBytes code
  let here ← getCurrNamespace
  let count := (bytes.length + 255) / 256
  let name (i : Nat) : Name := owner ++ cond (i == 0) `codeList (.mkSimple s!"codeList{i}")
  for i in (List.range count).reverse do
    let rest := if i+1 == count then toExpr ([] : List Nat) else mkConst (here ++ name (i+1))
    let some_ := ((bytes.drop (256*i)).take 256).foldr (fun b t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit b) t) rest
    discard <| addLiteral (mkIdent (name i)) (toTypeExpr (List Nat)) some_
  let list := mkIdent (owner ++ `codeList)
  elabCommand (← `(kernel_rfl $(mkIdent (owner ++ `codeListed)) : $list = $code))
  if count > 1 then
    let pages := mkIdent (owner ++ `codePages)
    let refs := (List.range count).map fun i => PageRef.mk (here ++ name i)
    discard <| addLiteral pages (toTypeExpr (Trie (List Nat))) (toExpr (index refs))
    let check := mkIdent (owner ++ `codePagesEq)
    let read := mkIdent (list.getId.appendAfter "Read")
    let eq := mkIdent (list.getId.appendAfter "ReadEq")
    elabCommand (← `(noncomputable def $read : Suffix := pageAt $list $(quote count) $pages))
    elabCommand (← `(kernel_rfl $check : index (pageTails $(quote count) $list) = $pages))
    Resume.glue (← `(theorem $eq : $read = suffixAt $list := pageAt_eq $check))
  return list

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- What the checks of an entry's flows share. -/
private structure Shared where
  nodes : Term
  witness : Term
  layout : Term
  code : Ident
  tables : Option Tables

private inductive CheckPath where
  | flow (p fs s goal : Term) (found : Part)
  | buffer (base fin up p x : Term) (found : Fill)

-- Frontend extensions belong to the pinned generator.
syntax (name := kernelAllCmd) "kernel_all " ident " : " "[" (ident " : " term),+ "]" : command

elab_rules : command
  | `(kernel_all $group:ident : [$[$ids:ident : $ts:term],*]) =>
    Resume.kernelAll group ids ts

elab "kernel_part " id:ident " : " group:ident k:num : command =>
  Resume.kernelPart id group k.getNat

register_option tarn.plainFlat : Bool := {
  defValue := false
  descr := "record checks for a standalone flat certificate"
}

-- A bin still pays for each member. Keep the three related head checks
-- together, and retain the smaller cap on stack-heavy step equations.
private def groupCap := 32

private structure Member where
  id : Ident
  type : Term
  kind : Obligation.Kind

/-- The check of `p` from `s` as a term, with a declaration `<name>Part<i>`
    for each of the parts found. -/
private def addParts (name : Name) (a : Shared) (path : CheckPath)
    (saved : Option Name := none) (fromPlan := false) : CommandElabM Term := do
  let count ← IO.mkRef 0
  let fresh (kind : String) : CommandElabM Ident := do
    return mkIdent (name.appendAfter s!"{kind}{← count.modifyGet fun i => (i,i+1)}")
  -- Remember classes in encounter order. A group spends the original
  -- budget of all its members and never consumes a Part or At number.
  let pending ← IO.mkRef (#[] : Array (Name × Array Member))
  let groups ← IO.mkRef 0
  let glue (c : Command) := match saved with
    | some key => Resume.savePath key c
    | none => Resume.glue c
  let restore ← IO.mkRef (#[] : Array Command)
  let flush (ms : Array Member) : CommandElabM Unit := do
    if h : ms.size = 1 then
      let m := ms[0]
      Resume.obligation m.kind 1 (← `(kernel_rfl $(m.id) : $(m.type)))
    else if !ms.isEmpty then
      let n ← groups.modifyGet fun i => (i,i+1)
      let group := mkIdent (name.appendAfter s!"Group{n}")
      let ids := ms.map (·.id)
      let ts := ms.map (·.type)
      let weight := ms.foldl (fun w m => w + m.kind.weight 1) 0
      Resume.weighted weight (← `(kernel_all $group : [$[$ids : $ts],*]))
      for id in ids, k in [:ids.size] do
        let c ← `(kernel_part $id : $group $(quote k))
        -- A saved buffer path skips addParts at join time.
        glue c
  let claim (type : Term) (kind := Obligation.Kind.path) (cls : Option Name := none)
      (back : Option (Term × Term) := none) : CommandElabM Term := do
    let part ← fresh "Part"
    let id ← match back with
      | none => pure part
      | some (original, proof) => do
        let id := mkIdent (part.getId.appendAfter "In")
        let c ← `(theorem $part : $original := $proof $id)
        restore.modify (·.push c)
        pure id
    let some cls := cls | do
      Resume.obligation kind 1 (← `(kernel_rfl $id : $type))
      return part
    let bins ← pending.get
    let i := bins.findIdx (·.1 == cls)
    let ms := ((bins[i]?).map Prod.snd |>.getD #[]).push ⟨id,type,kind⟩
    let full := ms.size ≥ (if cls == `head || cls == `step then min 3 groupCap else groupCap)
    let bin := (cls, if full then #[] else ms)
    pending.set (if i == bins.size then bins.push bin else bins.set! i bin)
    if full then flush ms
    return part
  let code := a.code
  let reader := mkIdent (code.getId.appendAfter "Read")
  let (read,bytes) ← if (← getEnv).contains ((← getCurrNamespace) ++ reader.getId) then
      pure ((reader : Term), (mkIdent (code.getId.appendAfter "ReadEq") : Term))
    else pure (← `(suffixAt $code), ← `(rfl))
  -- The sibling checks the literal equation. Restore the public Part
  -- type only after projecting every group used in this path.
  let plain := tarn.plainFlat.get (← getOptions)
  let indexed (paged : Bool) (original : Term) (twin : Tables → CommandElabM Term) (lemma : Name)
      (cls : Option Name) (kind := Obligation.Kind.basic) (finish : Option Term := none) : CommandElabM Term := do
    -- The specialized Replay is built by the elaborator in this module.
    -- A standalone file can check its specification directly.
    if plain && (finish.isSome || lemma == ``Indexed.opens) then return ← claim original kind cls
    let some t := a.tables | return ← claim original kind cls
    let back ← match finish with
      | some f => `($(mkCIdent lemma) (finish := $f) $(t.valid) $bytes)
      | none => if paged then `($(mkCIdent lemma) $(t.valid) $bytes) else `($(mkCIdent lemma) $(t.valid))
    claim (← twin t) kind cls (some (original,back))
  let part (type : Term) (cls : Option Name := none) := do claim (← `($type = true)) .path cls
  let small (type : Term) (cls : Option Name := none) := claim type .basic cls
  let check (type : Term) (cls : Option Name := none) := do small (← `($type = true)) cls
  let wordy ← IO.mkRef (none : Option Term)
  let literal (type : Name) (x : Expr) : CommandElabM Term := do
    let id ← fresh "At"
    discard <| addLiteral id (mkConst type) x
    return id
  let spot (x : Spot) := literal ``Spot (toExpr x)
  let stage (x : Stage) := literal ``Stage (toExpr x)
  let steps (ds : List Bool) : CommandElabM Term := do
    ds.foldrM (fun d t => do `($(if d then mkCIdent ``true else mkCIdent ``false) :: $t)) (← `([]))
  let (g,w,l) := (a.nodes,a.witness,a.layout)
  -- A long span is replayed in separate declarations. In an open buffer
  -- each intermediate cursor also certifies that the table was preserved.
  let replaySpan (s : Term) (b : Span) (cuts : List Cursor) (t : Kernel.CState) (held : Option Term) :
      CommandElabM (Term × Term) := do
    let span ← literal ``Span (toExpr b)
    let stop ← literal ``Kernel.CState (toExpr t)
    let found ← claim (← `(($l).spans.get (($l).key $s) = some $span))
    let mut u ← `(($s,($span).witness))
    let mut checks := []
    for cut in cuts do
      let id ← fresh "Cut"
      discard <| addLiteral id (toTypeExpr Cursor) (toExpr cut)
      let h ← match held with
        | some base =>
          indexed true (← `(heldPortion $w $code $base $u = some $id))
            (fun t => `(heldPortionIn $(t.low) $read $base $u = some $id))
            ``Indexed.portion (some `span) .path
        | none =>
          indexed true (← `(portionAt ($w).graph $code strideSize $u = some $id))
            (fun t => `(portionIn $(t.low) $read strideSize $u = some $id)) ``Indexed.directPortion none .path
      checks := h :: checks
      u := id
    let mut run ← match held with
      | some base =>
        indexed true (← `(heldSeries $w $code $base (($span).steps % strideSize) 0 $u = some $stop))
          (fun t => `(heldSeriesIn $(t.low) $read $base (($span).steps % strideSize) 0 $u = some $stop))
          ``Indexed.series none .path
      | none =>
        indexed true (← `(series ($w).graph $code (($span).steps % strideSize) 0 $u = some $stop))
          (fun t => `(advanceIn $(t.low) $read ($u).1 ⟨($span).steps % strideSize,($u).2⟩ = some $stop))
          ``Indexed.directLast none .path
    for h in checks, j in [:checks.length] do
      run ← if held.isSome then `(held_step (n := $(quote j)) $h $run) else `(series_step (n := $(quote j)) $h $run)
    let ends ← fresh "Part"
    Resume.run (← `(theorem $ends : ($l).sites.get ($stop).pc ≠ some 0 := by decide +kernel))
    let proof ← match held with
      | some base => `(held_next (l := $l) (w := $w) (code := $code) (base := $base) (s := $s) (b := $span) (t := $stop) $found $run $ends)
      | none => `(direct_next $found $run $ends)
    return (stop,proof)
  let ending (turn p x stop : Term) (kind : Obligation.Kind) := do
    indexed true (← `(Grow.endsAt $g $w $code $turn $p $x $stop = true))
      (fun q => `(Grow.endsAtIn $g $w ($(q.src)).bare ($(q.src)).size $(q.low) $(q.ids)
        $read $code $turn $p $x $stop = true)) ``Indexed.endsAt none kind
  let replay (q : Tables) := `(Replay.cached $g $w $l $code ($(q.src)).bare ($(q.src)).size $(q.low) $(q.ids) $read)
  let original ← `(Replay.original $g $w $l $code)
  let rec fill (base fin up turn p x : Term) : Fill → CommandElabM Term
    | .whole => do
      indexed true (← `(grows $g $w $l $code $base ($fin $original) $up $turn $p $x = true))
        (fun q => do `(($(← replay q)).whole $base ($fin $(← replay q)) $up $turn $p $x = true))
        ``Indexed.whole none .path (some fin)
    | .cell t y rest => do
      let stop ← literal ``Kernel.CState (toExpr t)
      let at_ ← stage y
      let guardProof ← indexed false (← `(($p).cellGuard $g $base $up $x = true))
        (fun t => `(($p).cellGuardIn ($(t.src)).bare $g $base $up $x = true))
        ``Indexed.guard (some `guard)
      let path ← indexed true (← `(Layout.below $l $w $code $base hops ($x).s = some $stop))
        (fun t => `(Layout.belowIn $l $(t.low) $read $code $base hops ($x).s = some $stop))
        ``Indexed.below (some `span)
      let step ← indexed true (← `(($p).cellStep $g $w $code $base $x $stop = some $at_))
        (fun t => `(($p).cellStepIn ($(t.src)).size ($(t.low)).bare $(t.ids) $g $w $read $code $base $x $stop = some $at_))
        ``Indexed.step (some `step)
      let next ← fill base fin up turn (← `(($p).onto true)) at_ rest
      `(Grow.cell_ok $guardProof $path $step $next)
    | .via path t => do
      let stop ← literal ``Kernel.CState (toExpr t)
      let mut cur ← `(($x).s)
      let mut jumps := []
      for state in path do
        let next ← literal ``Kernel.CState (toExpr state)
        let h ← indexed true (← `(heldHop $l $w $code $base $cur = some $next))
          (fun t => `(heldHopIn $l $(t.low) $read $code $base $cur = some $next))
          ``Indexed.hop (some `hop)
        jumps := h :: jumps
        cur := next
      let mut run ← indexed true (← `(Layout.below $l $w $code $base $(quote (hops - path.length)) $cur = some $stop))
        (fun t => `(Layout.belowIn $l $(t.low) $read $code $base $(quote (hops - path.length)) $cur = some $stop))
        ``Indexed.below (some `span)
      for jump in jumps do
        run ← `(heldHop_ok $jump $run)
      let end_ ← ending turn p x stop .basic
      `(Grow.endsBelow_ok (l := $l) (w := $w) (code := $code) (base := $base) (turn := $turn)
        (x := $x) (p := $p) (t := $stop) $run $end_)
    | .ending b cuts t => do
      let (stop,run) ← replaySpan (← `(($x).s)) b cuts t (some base)
      let end_ ← ending turn p x stop .path
      `(Grow.endsAt_ok (l := $l) (w := $w) (code := $code) (base := $base) (turn := $turn)
        (x := $x) (p := $p) (t := $stop) $run $end_)
    | .walk ds via y rest => do
      -- A saved walk names both its first and its last stage. For a
      -- single stride these must be the very same state. Longer saved
      -- walks need the split check even on a small graph.
      if fromPlan then
        match ds with
        | [] => throwError "empty saved buffer walk"
        | [_] => unless via = y do throwError "inconsistent saved single-stride stages"
        | _ => unless a.tables.isSome do throwError "saved buffer walk without indexed tables"
      let (at_,way) := (← stage y,← steps ds)
      let type ← `(($p).walks $g $w $l $code $base ($fin $original) $up $turn $way $x = some $at_)
      let first ← match ds, a.tables.filter (fun q => q.wide || fromPlan) with
        | d :: tail@(_ :: _), some q => do
          -- A single stride can retain both graph indexes. Give the
          -- following strides a fresh cache without renumbering parts.
          let id ← fresh "Part"
          let mid := mkIdent (id.getId.appendAfter "Via")
          discard <| addLiteral mid (mkConst ``Stage) (toExpr via)
          let one := mkIdent (id.getId.appendAfter "First")
          let more := mkIdent (id.getId.appendAfter "Rest")
          let weight := Obligation.Kind.path.weight 1
          if plain then
            Resume.weighted (weight / 2) (← `(kernel_rfl $one :
              ($p).strides $g $w $l $code $base ($fin $original) $up $turn $(quote d) $x = some $mid))
            Resume.weighted (weight - weight / 2) (← `(kernel_rfl $more :
              (($p).onto $(quote d)).walks $g $w $l $code $base ($fin $original) $up $turn $(← steps tail) $mid = some $at_))
            glue (← `(theorem $id : $type := Grow.walks_cons $one $more))
          else
            Resume.weighted (weight / 2) (← `(kernel_rfl $one :
              ($(← replay q)).step $base ($fin $(← replay q)) $up $turn $(quote d) $p $x = some $mid))
            Resume.weighted (weight - weight / 2) (← `(kernel_rfl $more :
              ($(← replay q)).walk $base ($fin $(← replay q)) $up $turn $(← steps tail) (($p).onto $(quote d)) $mid = some $at_))
            glue (← `(theorem $id : $type := Grow.walks_cons
              (Indexed.strides (finish := $fin) $(q.valid) $bytes $one) (Indexed.walks (finish := $fin) $(q.valid) $bytes $more)))
          pure (id : Term)
        | _, _ =>
          indexed true type (fun q => do
            `(($(← replay q)).walk $base ($fin $(← replay q)) $up $turn $way $p $x = some $at_))
            ``Indexed.walks none .path (some fin)
      `(Grow.walks_ok $first $(← fill base fin up turn (← `(($p).along $way)) at_ rest))
    | .fork y z yes no => do
      let (u,v) := (← stage y,← stage z)
      let first ← indexed true (← `(($p).ways $g $w $l $code $base $x = some ($u,$v)))
        (fun q => `(($p).waysIn ($(q.src)).bare ($(q.src)).size $(q.low) $(q.ids) $l $read $code $base $x = some ($u,$v)))
        ``Indexed.ways none .path
      `(Grow.ways_ok $first $(← fill base fin up turn (← `(($p).onto true)) u yes) $(← fill base fin up turn (← `(($p).onto false)) v no))
    | .nest y z inner body rest => do
      let (u,v,on) := (← stage y,← stage z,← literal ``Stand (toExpr inner))
      let first ← indexed false (← `(($p).enter $g $up $x = some ($u,$on)))
        (fun q => `(Grow.enterIn $g ($(q.src)).bare $up $x $p = some ($u,$on))) ``Indexed.enter none .path
      let close ← `(fun r : Replay => r.resumeAt $base $x $v $p)
      `(Grow.enter_ok $first $(← fill base close on (← `(none)) (← `(($p).child)) u body)
        $(← fill base fin up turn (← `(($p).afterChild)) v rest))
    | .turn t j test y z on back body rest => do
      let (u,v,on,back) := (← stage y,← stage z,← literal ``Stand (toExpr on),← literal ``Turn (toExpr back))
      let state (s : Kernel.CState) := literal ``Kernel.CState (toExpr s)
      let (t,j,test) := (← state t,← state j,← state test)
      let entry ← indexed true (← `(Layout.headAt $l $w $code $base ($x).s = some ($t,$j)))
        (fun q => `(Layout.headAtIn $l $(q.low) $read $code $base ($x).s = some ($t,$j)))
        ``Indexed.headAt (some `hop)
      let step ← indexed true (← `(Layout.below $l $w $code $base hops $j = some $test))
        (fun t => `(Layout.belowIn $l $(t.low) $read $code $base hops $j = some $test))
        ``Indexed.below (some `span)
      let branch ← indexed true (← `(Grow.testAt $g $w $code $test $p = some (($u).s,($v).s)))
        (fun q => `(Grow.testAtIn ($(q.src)).size ($(q.low)).bare $(q.ids) $read $code $test $p = some (($u).s,($v).s)))
        ``Indexed.testAt none
      let all ← match ← wordy.get with
        | some h => pure h
        | none => do
          let h ← check (← `(List.all $g DAG.wordy))
          wordy.set (some h)
          pure h
      let tests ← `(Grow.headChecks $g $w $t $j $p)
      let shape ← indexed false (← `(($tests).induction = true))
        (fun q => `((Grow.headChecksIn ($(q.src)).bare ($(q.src)).size $g $w $t $j $p).induction = true))
        ``Indexed.induction (some `head)
      let stable ← check (← `(($tests).stable)) (some `head)
      let stack ← indexed false (← `(($tests).stack = true))
        (fun q => `(Grow.stackIn $w ($(q.src)).size ($(q.low)).bare $(q.ids) $t $j $p = true))
        ``Indexed.stack (some `head)
      let state ← indexed false (← `(Grow.roundState $g $w $up $j ($u).s ($v).s $p $x = some (($u,$v),$on,$back)))
        (fun q => `(Grow.roundStateIn ($(q.src)).bare $(q.ids) $g $w $up $j ($u).s ($v).s $p $x = some (($u,$v),$on,$back)))
        ``Indexed.roundState none
      let first ← `(Grow.roundFrom $entry $step $branch (Grow.roundHead_ok $all $shape $stable $stack) $state)
      `(Grow.round_ok $first $(← fill base (← `(fun _ : Replay => nowhere)) on (← `(some $back)) (← `(($p).inside)) u body)
        $(← fill base fin up turn (← `(($p).onto true)) v rest))
  let rec go (p fs s goal past : Term) : Part → CommandElabM Term
    | .whole => do part (← `(checkIn none $g $w $l $code $p $fs $s $goal $past)) (some `checkIn)
    | .long d b cuts t x rest => do
      let (stop,run) ← replaySpan s b cuts t none
      let at_ ← spot x
      let step ← part (← `((stridesAt none $g $w $l $code (some $stop) $goal $past $(quote d) $p $fs $s).any (fun y => decide (y = $at_)))) (some `stridesAt)
      let next ← go (← `(($p).walkNext $(quote d))) (← `(($at_).1)) (← `(($at_).2)) goal past rest
      `(stride_at $run $step $next)
    | .walk ds x rest => do
      let at_ ← spot x
      let way ← steps ds
      let first ← part (← `(walked none $g $w $l $code $goal $past $way $p $fs $s $at_)) (some `walked)
      `(walked_ok $first $(← go (← `(($p).past $way)) (← `(($at_).1)) (← `(($at_).2)) goal past rest))
    | .fork x y yes no => do
      let (u,v) := (← spot x,← spot y)
      let first ← part (← `(forked $g $w $l $code $p $fs $s $u $v)) (some `forked)
      `(forked_ok $first $(← go (← `(($p).onto true)) (← `(($u).1)) (← `(($u).2)) goal past yes)
        $(← go (← `(($p).onto false)) (← `(($v).1)) (← `(($v).2)) goal past no))
    | .meet x y z yes no rest => do
      let (u,v,j) := (← spot x,← spot y,← spot z)
      let first ← part (← `(meets $g $w $l $code $p $fs $s $u $v $j)) (some `meets)
      let (meet,none_) := (← `(some ($j).2),← `(none))
      `(meets_ok $first $(← go (← `(($p).arm true)) (← `(($u).1)) (← `(($u).2)) meet none_ yes)
        $(← go (← `(($p).arm false)) (← `(($v).1)) (← `(($v).2)) meet none_ no)
        $(← go (← `(($p).onto true)) (← `(($j).1)) (← `(($j).2)) goal past rest))
    | .turn x y back turn rest => do
      let (u,v,z) := (← spot x,← spot y,← spot ([],back))
      let first ← part (← `(turns $g $w $l $code $p $fs $s $u $v ($z).2)) (some `turns)
      `(turns_ok $first $(← go (← `(($p).inside)) (← `(($u).1)) (← `(($u).2)) (← `(some ($z).2)) (← `(($p).leaves ($v).2)) turn)
        $(← go (← `(($p).onto true)) (← `(($v).1)) (← `(($v).2)) goal past rest))
    | .opens y filled rest => do
      let at_ ← stage y
      let first ← indexed true (← `(opens $g $w $p $fs $s $at_ = true))
        (fun q => do `(($(← replay q)).start $p $fs $s $at_ = true)) ``Indexed.opens (some `opens) .path
      let base ← `(($p).base)
      let inside (x : Term) : CommandElabM Term := do
        fill base (← `(fun r : Replay => r.close $p $x)) (← `(⟨none,$base+1,[]⟩)) (← `(none)) (← `(($p).fills)) at_ filled
      match rest with
      | none => `(opens_last $first $(← inside (← `(none))))
      | some (x,rest) => do
        let u ← spot x
        `(opens_ok (x := $u) $first $(← inside (← `(some $u))) $(← go (← `(($p).onto true)) (← `(($u).1)) (← `(($u).2)) goal past rest))
  let result ← match path with
  | .flow p fs s goal found => go p fs s goal (← `(none)) found
  | .buffer base fin up p x found => fill base (← `(fun _ : Replay => $fin)) up (← `(none)) p x found

  for (_, ms) in ← pending.get do flush ms
  for c in ← restore.get do glue c
  return result

section ArrayPaths
open Procedure.ArrayCall

deriving instance ToExpr for Layout
deriving instance ToExpr for Numbering
deriving instance ToExpr for Window
deriving instance ToExpr for Cut

private def checked (name : Name) (test : Term) : CommandElabM Term := do
  let id := mkIdent name
  Resume.obligation .path 1 (← `(kernel_rfl $id : $test = true))
  return id

private def equation (name : Name) (lhs rhs : Term) : CommandElabM Term := do
  let id := mkIdent name
  Resume.obligation .path 1 (← `(kernel_rfl $id : $lhs = $rhs))
  return id

private def constantOf {α : Type} [ToExpr α] (name : Name) (v : α) : CommandElabM Ident := do
  let id := mkIdent name
  discard <| addLiteral id (toTypeExpr α) (toExpr v)
  return id

private def childOwner (i : Nat) := `program ++ Name.mkSimple s!"callee{i}"

/-- The lookup tables are proposals. Materialize them once so every
    sibling checks its own reads without constructing the same tries.
    The byte list is tied to the actual deployed account by codeListed. -/
private def indexedInterval (beside : Name) (i : Nat) (r : Site) : CommandElabM Ident := do
  let owner := childOwner i
  let raw := mkCIdent (beside ++ .mkSimple s!"interval{i}")
  let id := mkIdent (owner ++ `interval)
  let layout ← constantOf (owner ++ `layout) r.layout
  let names ← constantOf (owner ++ `names) r.names
  let bytes ← addBytes (mkCIdent (beside ++ .mkSimple s!"runtime{i}")) owner
  elabCommand (← `(noncomputable def $id : Procedure.ArrayCall.Interval :=
    {$raw with site := {($raw).site with layout := $layout, names := $names, target := $bytes}}))
  return id

/-- Child and caller use exactly the same path splitter. -/
private def bufferPath (owner : Name) (a : Shared) (base fin up p x : Term)
    (found : Unit → Option (Found Fill)) : CommandElabM Term := do
  let run := mkIdent (owner ++ `walk)
  if (← Resume.missing run.getId) && !(← Resume.replayPath run.getId) then
    let some path := found () | throwError "cannot trace buffer path {owner}"
    let proof ← addParts (owner ++ `step) a (.buffer base fin up p x path.parts) (some run.getId)
    Resume.savePath run.getId (← `(theorem $run :
      grows $(a.nodes) $(a.witness) $(a.layout) $(a.code) $base $fin $up none $p $x = true := $proof))
  return run

/-- Use the same 256-byte suffixes as addBytes. Each sibling only
    decodes its own range, even if the previous range ends in PUSH data. -/
private def independentCode (owner : Name) (bytes : List Nat) : CommandElabM Term := do
  let stride := 8 * stretch
  let mut rest := bytes
  let mut skip := 0
  let mut checks := []
  for i in [:bytes.length / stride] do
    let some next := Procedure.ArrayCall.scan rest skip stride | throwError "unsafe procedure image"
    let suffix := if i == 0 then `codeList else Name.mkSimple s!"codeList{i*stride/256}"
    let code := mkIdent (owner ++ suffix)
    let id ← equation (owner ++ Name.mkSimple s!"image{i}")
      (← `(Procedure.ArrayCall.scan $code $(quote skip) $(quote stride))) (← `(some $(quote next)))
    checks := id :: checks
    rest := rest.drop stride
    skip := next
  let i := checks.length
  let suffix := if i == 0 then `codeList else Name.mkSimple s!"codeList{i*stride/256}"
  let code ← if rest.isEmpty then `(([] : List Nat)) else `($(mkIdent (owner ++ suffix)))
  let mut proof ← checked (owner ++ `imageEnd) (← `(EVM.Satellite.independent $code $(quote skip)))
  for h in checks do proof ← `(Procedure.ArrayCall.scan_ok $h $proof)
  return proof

private def arrayBoundary (owner : Name) (a b site g code : Term) (bytes : List Nat) : CommandElabM Term := do
  let safe ← checked (owner ++ `lengthSafe) (← `((Procedure.ArrayCall.Length.mk ($a).slot ($site).count).safe $b))
  let image ← independentCode owner bytes
  let stub ← checked (owner ++ `stub) (← `(Procedure.ArrayCall.crossing $code [0] ($site).pc
    ($a).base ($site).count ($site).addr ($site).copy ($site).params.length ($site).reuse))
  let call ← `(Procedure.ArrayCall.Site.crossing_ok (r := $site) $image (by decide +kernel) $stub)
  let dest ← checked (owner ++ `destination) (← `(EVM.isDest $code ($site).pc))
  let back ← checked (owner ++ `returnDest) (← `(EVM.isDest $code ($site).back))
  let stable ← checked (owner ++ `stable) (← `((($g).take (($a).top+1)).all (avoids ($b).binds)))
  `(Procedure.ArrayCall.Site.boundary_ok (r := $site) (top := ($a).top) $safe $call $dest $back $stable)

private def projectionRows (owner : Name) (site a b : Term) (used : List Nat)
    (src valid : Name) : CommandElabM Term := do
  let set ← constantOf (owner ++ `membership) (members used)
  let eq ← equation (owner ++ `membersEq) (← `(Procedure.ArrayCall.members ($site).used)) set
  let roots ← checked (owner ++ `roots) (← `(($site).covers $set $b))
  let dst := mkIdent (owner ++ `tries)
  let rows ← `(($site).rows $(mkCIdent src) ($dst).src ($a).slot $set)
  let mut tail : Option Term := none
  for i in (List.range (max 1 ((used.length + stretch - 1) / stretch))).reverse do
    let lo := quote (i*stretch)
    let name := owner ++ Name.mkSimple s!"projection{i}"
    match tail with
    | none => tail := some (← checked name (← `((($rows).drop $lo).all id)))
    | some rest =>
      let h ← checked name (← `(((($rows).drop $lo).take $(quote stretch)).all id))
      tail := some (← `(all_drop (l := $rows) (lo := $lo) $(quote stretch) $h $rest))
  let some proof := tail | throwError "missing graph projection"
  `(Procedure.ArrayCall.Site.projectAt_ok (r := $site) (slot := ($a).slot)
    $(mkCIdent valid) $(mkIdent (owner ++ `srcGraph0)) $eq $roots $proof)

private def childPath (owner : Name) (a b site g code : Term)
    (win : Window) (body : Grow) (r : Site) (limit : Nat) (graph : Option (Name × Name))
    (tables : Option Tables) : CommandElabM Term := do
  let p ← constantOf (owner ++ `body) (r.localBody body)
  let lhs ← equation (owner ++ `mapped) (← `(($site).localBody $b)) p
  let bytes := mkIdent (owner ++ `codeList)
  let boundary ← arrayBoundary owner a b site g code r.target
  let projection ← match graph with
    | some (src,valid) => projectionRows owner site a b r.used src valid
    | none => checked (owner ++ `projection) (← `(($site).projection $g ($a).slot $b))
  let carries ← checked (owner ++ `carries) (← `(($site).carries ($a).slot $b))
  let wrapper ← checked (owner ++ `wrapper) (← `(($site).framed $a $p))
  let fin ← `(Procedure.ArrayCall.finish $bytes ($site).done_ (($site).cursor $a))
  let terms : Shared := ⟨← `(($site).nodes),← `(($site).words),← `(($site).layout),bytes,tables⟩
  let proof ← bufferPath owner terms (← `(($site).home)) fin (← `(($site).up)) p (← `(($site).stage $a))
    (fun _ => Found.fill limit r.nodes r.words r.layout r.target r.home (Procedure.ArrayCall.finish r.target r.done_ (r.cursor win))
      r.up none (r.localBody body) (r.stage win))
  let id := mkIdent (owner ++ `valid)
  Resume.glue (← `(theorem $id : ($site).valid $g $code ($a).base ($a).top ($a).slot $b = true :=
    Procedure.ArrayCall.Site.assemble (a := $a) (r := $site) $boundary $projection $carries $lhs $wrapper $proof))
  return id

/-- Record the caller state once per return. The suffix can then be checked
    without replaying the calls that precede it. -/
private def arrayPaths (name : Ident) (plan : Procedure.ArrayCall.Plan) (entry : CheckedEntry)
    (w l code : Ident) (words : Witness) (bytes : List Nat) (valid : Ident)
    (tables : Option Tables) : CommandElabM Unit := do
  unless ← Resume.missing valid.getId do return
  let limit := (← forced).getD most
  let lay ← liftTermElabM do unsafe Term.evalTerm Layout (mkConst ``Layout) l
  let l ← constantOf `program.entry.layout lay
  let e := entry.name
  let g ← `(($e).nodes)
  let terms : Shared := ⟨g,w,l,code,tables⟩
  let nodes := entry.value.nodes
  let some (win,rest,x) := plan.start entry.value words lay bytes | throwError "cannot open array window"
  let a ← constantOf `program.entry.window win
  let init ← constantOf `program.entry.opened rest
  let first ← constantOf `program.entry.initial x
  let ready ← checked `program.entry.ready (← `(($name).ready $e $w $l))
  let prefixBody := entry.value.body.take plan.prefixSteps
  let some prefixPath := Found.of limit [] nodes words lay bytes (some plan.entry) prefixBody [] (cut 0 [])
    | throwError "cannot trace the caller before the first array"
  let front ← addParts `program.entry.prefixStep terms
    (.flow (← `((($e).body).take ($name).prefixSteps)) (← `([])) (← `(cut 0 [])) (← `(some ($name).entry)) prefixPath.parts)
  let start ← equation `program.entry.start (← `(($name).start $e $w $l $code)) (← `(some ($a,$init,$first)))
  let mut state := (rest,x)
  let mut cur : Term := init
  let mut at_ : Term := first
  let mut steps := []
  for c in plan.calls, i in [:plan.calls.length] do
    let owner := `program ++ .mkSimple s!"before{i}"
    let interval := mkIdent (.mkSimple s!"frame{i}")
    let site ← `(($interval).site)
    let (rest,x) := state
    let some cut := win.splitAt c rest | throwError "invalid array interval {i}"
    let some y := cut.before.leads nodes words bytes win.base (lay.way words bytes win.base) false
        (cut.arrive win c.site nodes words bytes) win.up x.1 win.top x.2 | throwError "no continuation at array interval {i}"
    let b ← constantOf (owner ++ `cut) cut
    let next ← constantOf (owner ++ `next) y
    let split ← equation (owner ++ `split) (← `(($a).splitAt $interval $cur)) (← `(some $b))
    let safe ← checked (owner ++ `safe) (← `(($b).safe $a $interval $g))
    let fin ← `(($b).resume $a $site $g $w $code $next)
    let pre ← bufferPath owner terms (← `(($a).base)) fin (← `(($a).up)) (← `(($b).before)) (← `(($a).stage $at_))
      (fun _ => Found.fill limit nodes words lay bytes win.base (cut.resume win c.site nodes words bytes y)
        win.up none cut.before (win.stage x))
    let child := mkIdent (childOwner i ++ `valid)
    let actual := mkIdent (childOwner i ++ `interval)
    let step ← `(Procedure.ArrayCall.Window.step (c := $actual) (x := $at_) (y := $next) $split $safe $child $pre)
    steps := step :: steps
    state := (cut.after,y)
    at_ := next
    cur ← `(($b).after)
  let quiet ← checked `program.entry.quiet (← `(($a).tail.deaf))
  let fin ← `(($a).finish $g $w $l $code)
  let post ← bufferPath `program.afterCalls terms (← `(($a).base)) fin (← `(($a).up)) cur (← `(($a).stage $at_))
    (fun _ => Found.fill limit nodes words lay bytes win.base (win.finish nodes words lay bytes)
      win.up none state.1 (win.stage state.2))
  let mut run ← `(Procedure.ArrayCall.Window.last (a := $a) (x := $at_) $quiet $post)
  for step in steps do run ← `($step $run)
  Resume.glue (← `(theorem $valid : ($(mkIdent `program.entry.indexed)).check $e $w $l $code = true :=
    Procedure.ArrayCall.Plan.assemble (plan := $(mkIdent `program.entry.indexed)) $ready $front $start $run))

/-- Only the source, caller image and cuts are common to the accounts.
    The caller proves the cuts against the source in arrayPaths. -/
private structure Frames where
  entry : CheckedEntry
  window : Window
  bodies : Array Grow
  code : Ident

private initialize frames : SimplePersistentEnvExtension (Name × Frames) (Array (Name × Frames)) ←
  registerSimplePersistentEnvExtension {addEntryFn := Array.push, addImportedFn := Array.flatten}

private def sharedFrames : CommandElabM (Option Frames) := do
  let space ← getCurrNamespace
  return ((frames.getState (← getEnv)).find? (·.1 == space)).map Prod.snd

elab "tx_frames " source:ident runtime:ident : command => Read.withRoom (serial := true) <| Resume.upTo do
  if ← Resume.checkShard then return
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  Read.finishLink src
  let here ← getCurrNamespace
  let under ← if !(← getEnv).contains (here ++ `under) then pure [] else liftTermElabM do
    unsafe Term.evalTerm (List Nat) (toTypeExpr (List Nat)) (mkCIdent (here ++ `under))
  let entry ← addEntry (mkIdent (`_root_ ++ src ++ `read)) (under := under)
  let code ← if ← entry.value.large then addBytes runtime else pure runtime
  unless ← Resume.fanout do return
  let plan ← liftTermElabM do
    unsafe Term.evalTerm Procedure.ArrayCall.Plan (mkConst ``Procedure.ArrayCall.Plan) (mkCIdent (here ++ `arrayPlan))
  let .built base _ (.loop h top _ _ rest) lead out tail := entry.value.body.drop plan.prefixSteps
    | throwError "missing array window"
  let win : Window := ⟨base,top,h.i,plan.count,lead,out,tail⟩
  discard <| constantOf `program.entry.window win
  let mut bodies := #[]
  let mut cur := rest
  for c in plan.calls, i in [:plan.calls.length] do
    let some b := win.splitAt c cur | throwError "invalid array interval {i}"
    discard <| constantOf (`program ++ .mkSimple s!"before{i}" ++ `cut) b
    bodies := bodies.push b.body
    cur := b.after
  modifyEnv fun env => frames.addEntry env (here,⟨entry,win,bodies,code⟩)
  Resume.stop

elab "tx_account " idx:num : command => Read.withRoom (serial := true) <| Resume.upTo do
  if ← Resume.checkShard then return
  let i := idx.getNat
  let some shared ← sharedFrames | throwError "missing caller interface"
  let some body := shared.bodies[i]? | throwError "unknown returning account {i}"
  let here ← getCurrNamespace
  let raw := mkCIdent (here ++ .mkSimple s!"interval{i}")
  let c ← liftTermElabM do unsafe Term.evalTerm Interval (mkConst ``Interval) raw
  let interval ← indexedInterval here i c.site
  let owner := childOwner i
  let words := mkIdent (owner ++ `words)
  elabCommand (← `(noncomputable def $words : Witness := ($interval).site.words))
  let site ← `(($interval).site)
  let tables ← addUpper owner (← `(($site).nodes)) c.site.nodes words c.site.words
  let b := mkIdent (`program ++ .mkSimple s!"before{i}" ++ `cut)
  let indexed := max c.site.nodes.length c.site.words.facts.length > stretch || (← forced).isSome
  -- Inside the child's theorem namespace, codeList names its own image.
  -- The crossing and the two jump destinations belong to the caller.
  let caller := mkCIdent (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo shared.code)
  discard <| withTables tables <| childPath owner (mkIdent `program.entry.window) (← `(($b).body)) site
    (← `(($(shared.entry.name)).nodes)) caller shared.window body c.site ((← forced).getD most)
    (if indexed then shared.entry.graph else none)
  if ← Resume.fanout then Resume.stop

end ArrayPaths

/-- The arms inside the method `m`, in the order of `Flow.methods`. -/
private def innerNames (m : String) (p : Flow) : List String :=
  (List.range p.methods.length).map fun i => s!"{m}{i+1}"

/-- The names of the arms of `p`, a table that asks for the methods in this
    order: those of `Flow.methods`. -/
private def doorNames : Flow → List String → Option (List String)
  | .choose _ (.method a) b,m::n::ms => (m :: innerNames m a ++ ·) <$> doorNames b (n::ms)
  | .choose _ a b,m::n::ms => (innerNames m a ++ ·) <$> doorNames b (n::ms)
  | .method a,[m] => some (m :: innerNames m a)
  | .require _ _ q,ms | .read _ _ q,ms | .arg _ _ q,ms => doorNames q ms
  | p,[m] => some (innerNames m p)
  | _,_ => none

/-- The names of the arms where `tx_segments` gives none: an arm of the table
    has its method's name, `receive` or `fallback`, and the arms inside
    one, after calls, are `<method>1`, `<method>2` and so on. -/
private def blockNames (at_ : Syntax) (src : Name) (body : Flow) : CommandElabM (Array Ident) := do
  if body.methods.isEmpty then return #[]
  let env ← getEnv
  let ask := "name the blocks: `states [..]`"
  let some (_,ms) := (External.tables.getState env).find? (·.1 == src)
    -- Raw entries have no selectors. Name their continuations by position
    -- in the same order that the checker consumes the blocks.
    | return (innerNames "arm" body).toArray.map fun x => mkIdent (.mkSimple x)
  let (receive,fallback) := (((External.doors.getState env).find? (·.1 == src)).map (·.2)).getD (false,false)
  let table := cond receive ["receive"] [] ++ ms.toList.map (·.getString!) ++ cond fallback ["fallback"] []
  let some names := doorNames body table
    | throwErrorAt at_ "the blocks of {src} are not one for each of {table}, {ask}"
  if let some x := names.find? fun x => 1 < names.count x then
    throwErrorAt at_ "two blocks of {src} would be {x}, {ask}"
  return names.toArray.map fun x => mkIdent (.mkSimple x)

/-- The arms of a table in the order of the build, `receive` first and the
    fallback last. -/
private def armsOf : Flow → List Flow
  | .require _ _ p | .read _ _ p | .arg _ _ p => armsOf p
  | .method p => [.method p]
  | .choose _ (.method a) p => .method a :: armsOf p
  | .choose _ a b => armsOf a ++ armsOf b
  | .branch _ (.method a) p q => .method a :: armsOf p ++ [q]
  | .branch _ a b q => armsOf a ++ armsOf b ++ [q]
  | _ => []

/-- `names`, which are in the order of the source, or without them those of
    `blockNames`, for a table that asks for the methods in the order `t`. A
    region has some of the blocks that an arm has in the source. -/
private def orderedNames (at_ : Syntax) (src : Name) (t : Asking.Asks) (body : Flow) (names : Option (Array Ident)) :
    CommandElabM (Array Ident) := do
  let env ← getEnv
  let some (_,ms) := (External.tables.getState env).find? (·.1 == src) | throwErrorAt at_ "{src} has no table of methods"
  let (receive,fallback) := (((External.doors.getState env).find? (·.1 == src)).map (·.2)).getD (false,false)
  let table := cond receive ["receive"] [] ++ ms.toList.map (·.getString!) ++ cond fallback ["fallback"] []
  let front := cond receive 1 0
  let places := cond receive [0] [] ++ t.order.map (front + ·) ++ cond fallback [front + ms.size] []
  let arms := armsOf body
  unless arms.length == places.length do
    throwErrorAt at_ "the order of {src} has {arms.length} arms for each of {table}"
  let parts := places.zip arms
  let mut out := #[]
  for (k,p) in parts do
    match names with
    | some xs =>
      let before := (parts.filter (·.1 < k)).foldl (fun n x => n + x.2.methods.length) 0
      out := out ++ xs.extract before (before + p.methods.length)
    | none =>
      let m := table.getD k ""
      let xs := match p with | .method p => m :: innerNames m p | p => innerNames m p
      out := out ++ (xs.map fun x => mkIdent (.mkSimple x)).toArray
  return out

/-- How many methods the table of an entry has, 0 without one, and whether
    it has a `receive`. -/
elab "table_of% " f:ident : term => do
  let src ← realizeGlobalConstNoOverloadWithInfo f
  let env ← getEnv
  let mine {α : Type} (xs : Array (Name × α)) := (xs.find? (·.1 == src)).map (·.2)
  return toExpr (((mine (External.tables.getState env)).map (·.size)).getD 0,((mine (External.doors.getState env)).map (·.1)).getD false)

/-- Produce one standalone child body check and one binding check for
    each call. Local blocks, including split straight stretches, keep
    their ordinary checks. The join only connects named declarations. -/
private def addDeployed (plan : Procedure.Plan) (entry : CheckedEntry)
    (w l code infos : Ident) (named : Nat → String → Ident) : CommandElabM Term := do
  let count := plan.calls.length
  let program := mkIdent `program
  let low := mkIdent `program.entry.lowWords
  Resume.obligation .nodes entry.value.nodes.length (← `(theorem $low : ($w).low.all wordy = true := by decide +kernel))
  let checked (i : Nat) (kind : String) := mkIdent (`program ++ .mkSimple s!"callee{i}" ++ .mkSimple kind)
  for (_,weight) in plan.accounts, i in [:plan.accounts.length] do
    let child := mkIdent (.mkSimple s!"child{i}")
    Resume.obligation .block weight (← `(theorem $(checked i "body0") : ($child).check = true := by decide +kernel))
  let mut proof ← `(Checked.nil)
  for (i,k) in plan.calls.zipIdx.reverse do
    let child := mkIdent (.mkSimple s!"child{i}")
    let site := mkIdent (.mkSimple s!"site{k}")
    let label := count-1-k
    let valid := checked i s!"site{k}"
    let some (_,weight) := plan.accounts[i]? | throwError "unknown account {i}"
    Resume.obligation .block weight (← `(theorem $valid :
      ($site).check $child $w $l $code $infos $(quote label) = true := by decide +kernel))
    let pin := mkIdent (.mkSimple s!"pin{i}")
    let room := mkIdent `room
    let real := mkIdent `real
    proof ← `(Procedure.Binding.attach (bs := ($program).drop $(quote (count+2+k)))
      $(checked i "body0") $valid $low $pin (Procedure.fitsWords (p := $child)
        (largest := $(quote plan.largest)) $room (by decide +kernel)) (fun _ => $real) $proof)
  for k in (List.range (count+1)).reverse do
    proof ← `(Checked.cons (bs := ($program).drop $(quote (k+1))) $(named k "Check") $proof)
  return proof

private def addDeployedClaim (accounts : List (Nat × Nat)) (largest : Nat) (src : Name) (source account : Ident)
    (large : Bool) (proof : Term) : CommandElabM Unit := do
  if ← Resume.partly then Resume.stop
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  let (cd,pre) := (mkIdent `cd,mkIdent `pre)
  let mut goal ← `(Runs $cd $pre $account ($source $cd $pre))
  let mut value ← `($proof $eq $pre)
  if large then
    value ← `(at_code (P := fun c => Runs $cd $pre c ($source $cd $pre)) $(mkIdent `codeListed) $value)
  for ((addr,_),i) in accounts.zipIdx.reverse do
    let child := mkIdent (.mkSimple s!"runtime{i}")
    let pin := mkIdent (.mkSimple s!"pin{i}")
    goal ← `(∀ ($pin : ($cd).chain.codeAt $(quote addr) = $child), $goal)
    value ← `(fun $pin => $value)
  let (real,room) := (mkIdent `real,mkIdent `room)
  elabCommand (← `(theorem $(mkIdent `bytecode) : ∀ ($cd : TxCall) ($pre : Own)
      ($real : ($cd).Padded) ($room : ($cd).size + $(quote largest) < 2^256), $goal :=
    fun $cd $pre $real $room => $value))

/-- Read data, never execute a witness-provided search. Missing hints
    (older witnesses or a different part budget) retain ordinary discovery.
    A proposed cut still goes through every check in addParts. -/
private def savedPaths (w : Ident) (limit n : Nat) : CommandElabM (Option (Array (Option Found))) := do
  let beside := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w).getPrefix
  let name := beside ++ Name.mkSimple s!"flatPaths{limit}"
  let some decl := (← getEnv).find? name | return none
  let some (.lit (.strVal text)) := decl.value? | throwError "expected literal path plan {name}"
  let some ps := PathPlan.decode text | throwError "invalid path plan {name}"
  unless ps.size == n do throwError "path plan {name} has {ps.size} blocks, expected {n}"
  trace[Tarn.segments] "using saved paths for {n} blocks"
  return some ps

/-- That `code` does what the entry says, from the blocks `xs` that the witness
    proposes. Their bodies come from the entry, and `blocksFollow` is that they
    are all of it. A block that starts at an arm goes by its name, and one of
    the table by its place, below `program` where no arm can have a name. The
    name of an arm inside a block is another one of that block.
    Several small blocks share a declaration, and the body of a large one is
    checked in parts. -/
private def addBlocks (entry : CheckedEntry) (w l code : Ident) (labels : Array Ident) (witness : Witness)
    (bytes : List Nat) (xs : List (Exit × Info)) (split : Option Sharing.Split := none)
    (deployed : Option Procedure.Plan := none) (tables : Option Tables) : CommandElabM Term := do
  let large ← entry.value.large
  let most := (← forced).getD most
  let flow := entry.value.body
  let exits := xs.map (·.1)
  let bodies : List Flow := match deployed,split with
    | some plan,_ => Procedure.bodies flow plan.cuts
    | _,none => (flow.bodies exits).1
    | _,some s => (s.blocks exits).map Block.body
  let blocks := (bodies.zip xs).map fun (p,x,i) => (Block.mk p x,i)
  let n := blocks.length
  let marks := (match split with | none => flow.marks exits | some s => s.marks flow exits).zip labels.toList
  let named (k : Nat) (what : String) : Ident :=
    let name := ((marks.find? (·.1 == (k,true))).map (·.2.getId)).getD (`program ++ .mkSimple s!"at{k}")
    mkIdent (name.appendAfter what)
  -- Each continuation after a call belongs to the same caller. A
  -- shared body can have several layouts, one per caller stack depth.
  let procedure (k : Nat) : Name :=
    if exits[k]? matches some .back then
      `program ++ .mkSimple s!"region{(split.map (·.base)).getD k}"
    else
    let method := marks.reverse.find? fun ((i,own),_) => own && i ≤ k
    (method.map fun m => `program ++ m.2.getId).getD `program.entry
  let obligation (k : Nat) (kind : String) := mkIdent (procedure k ++ .mkSimple s!"{kind}{k}")
  let (names,infos) := (mkIdent `program,mkIdent `infos)
  let here ← getCurrNamespace
  for (b,i) in blocks, k in [0:n] do
    discard <| addLiteral (named k "Block") (mkConst ``Block) (toExpr b) (run := entry.runs)
    discard <| addLiteral (named k "Info") (mkConst ``Info) (toExpr i) (run := entry.runs)
  for ((k,own),x) in marks do
    unless own do
      for (what,type) in [("Block",``Block),("Info",``Info)] do
        discard <| addLiteral (mkIdent (x.getId.appendAfter what)) (mkConst type) (mkConst (here ++ (named k what).getId))
          (run := entry.runs)
  let type := mkApp (mkConst ``List [0]) (mkConst ``Block)
  discard <| addLiteral names type (Thunk.mk fun _ => (List.range n).foldr
    (fun k t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Block) (mkConst (here ++ (named k "Block").getId)) t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Block))) (run := entry.runs)
  discard <| addLiteral infos (mkApp (mkConst ``Trie) (mkConst ``Info)) (toExpr (index (blocks.reverse.map (·.2))))
    (run := entry.runs)
  let follow := mkIdent `blocksFollow
  let g ← `(($(entry.name)).nodes)
  let source := mkIdent `program.source
  let routing := mkIdent `program.entry.wiring0
  let expand := mkIdent `program.entry.expansion0
  if deployed.isSome then
    Resume.obligation .block n (← `(theorem $follow : recalls $names $(entry.name) = true := by decide +kernel))
  else if let some s := split then
    discard <| addLiteral source type (toExpr s.program.blocks) (run := entry.runs)
    let len ← `(($g).length)
    let root ← `(($names).length - 1)
    let count := s.program.blocks.length
    Resume.obligation .block count (← `(theorem $follow : recalls $source $(entry.name) = true := by decide +kernel))
    Resume.obligation .block n (← `(theorem $routing :
      wired $len (extras $len $names) $names $root .pass = true := by decide +kernel))
    Resume.obligation .block (n+count) (← `(theorem $expand :
      spliced $len $names $root .pass = spliced $len $source (($source).length - 1) .pass := by decide +kernel))
  else
    elabCommand (← `(theorem $follow : follows $names $(entry.name) = true := by decide +kernel))
  let layout ← liftTermElabM do unsafe Term.evalTerm Layout (mkConst ``Layout) l
  -- Compile the three folds once. Transport each finished block back
  -- to the public layout, so the join never has to compare the tries.
  let (cuts,same) ← if large then do
      let lit ← constantOf `program.entry.cuts layout
      pure (lit, some (← equation `program.entry.cutsEq l lit))
    else pure (l,none)
  let saved ← if large && deployed.isNone && split.isNone then savedPaths w most n else pure none
  let found := blocks.toArray.mapIdx fun k (b,i) => Thunk.mk fun _ =>
    if let some ps := saved then ps[k]?.join
    else if large then Found.of most [] entry.value.nodes witness (i.layout layout) bytes i.out b.body i.low i.entry
    else none
  let cost (k : Nat) := if large then ((found[k]?).bind (·.get)).elim (most+1) (Found.alone · most) else ((blocks[k]?).map (·.1.body.steps)).getD 0
  let check (k : Nat) (table := cuts) : CommandElabM Term :=
    `(blockOk $g $w $table $code $infos $(quote (n-1-k)) $(named k "Block"))
  let finish (k : Nat) (h : Term) : CommandElabM Unit := do
    let proof ← match same with
      | some eq => `(blockOfLayout $eq $h)
      | none => pure h
    Resume.glue (← `(theorem $(named k "Check") : $(← check k l) = true := $proof))
  let mut k := 0
  let localCount := n - (deployed.map (·.calls.length)).getD 0
  while k < localCount do
    unless ← Resume.missing (named k "Check").getId do
      k := k+1
      continue
    let mut (size,sum) := (1,cost k)
    while k+size < localCount && procedure (k+size) == procedure k && sum + cost (k+size) ≤ (if large then most else portion) do
      (size,sum) := (size+1,sum+cost (k+size))
    let ids := (List.range size).map (k + ·)
    if size == 1 then
      let proof := obligation k "block"
      let parts : Part := ((found[k]?.bind (·.get)).map Found.parts).getD .whole
      match parts with
      | .whole => Resume.obligation .block sum (← `(theorem $proof : $(← check k) = true := by decide +kernel))
      | x =>
        let (b,info,at_) := (named k "Block",named k "Info",named k "At")
        elabCommand (← `(kernel_rfl $at_ : ($infos).get $(quote (n-1-k)) = some $info))
        -- A region has its own joins.
        let own := named k "Layout"
        let apart := (xs[k]?).any (·.2.joins.isSome)
        if apart then elabCommand (← `(noncomputable def $own : Layout := ($info).layout $cuts))
        let body ← addParts (obligation k "path").getId ⟨g,w,cond apart own cuts,code,tables⟩
          (.flow (← `(($b).body)) (← `(($info).low)) (← `(($info).entry)) (← `(($info).out)) x)
          (fromPlan := saved.isSome)
        Resume.glue (← `(theorem $proof : $(← check k) = true :=
          block_of $at_ $body (by decide +kernel) (by decide +kernel)))
      finish k proof
    else if let some last := ids.getLast? then
      let whole := obligation k "blocks"
      let all ← ids.dropLast.foldrM (fun k acc => do `($(← check k) && $acc)) (← check last)
      Resume.obligation .block sum (← `(theorem $whole : $all = true := by decide +kernel))
      let mut rest : Term := whole
      for j in ids do
        let part ← if j == last then pure rest else `((Bool.and_eq_true_iff.mp $rest).1)
        finish j part
        rest ← `((Bool.and_eq_true_iff.mp $rest).2)
    k := k + size
  if let some plan := deployed then
    let stack ← addDeployed plan entry w l code infos named
    let start := mkIdent `blocksStart
    elabCommand (← `(theorem $start : (Program.mk $g $names).starts $infos = true := by decide +kernel))
    return ← `(fun eq => Procedure.runsEntry (bs := $names) eq $(entry.same) $(mkIdent `upperCheck)
      (by decide +kernel) $follow $start (by decide +kernel) (by decide +kernel) $stack)
  let checked := mkIdent `checked
  let proof ← (List.range n).foldrM (fun k t => `(stretch_cons $(named k "Check") $t)) (← `(rfl))
  Resume.glue (← `(theorem $checked : stretchOk $g $w $l $code $infos $names $(quote n) = true := $proof))
  let start := mkIdent `blocksStart
  elabCommand (← `(theorem $start : (Program.mk $g $names).starts $infos = true := by decide +kernel))
  let upper := mkIdent `upperCheck
  if split.isSome then
    return ← `(Program.does_selective (n := $(quote n)) $(entry.same) $upper (by decide +kernel) $follow $routing $expand $start (by decide +kernel) $checked)
  `(Program.does (n := $(quote n)) $(entry.same) $upper $follow $start (by decide +kernel) $checked)

namespace LocalProof
open Procedure.ArrayCall.Local

theorem does {a b : Entry} {w l code} {plan : Procedure.ArrayCall.Local.Plan}
    (same : b.Same a) (v : Valid b.nodes w)
    (ok : plan.check b w l code = true) (calls : Evidence code plan.route) :
    Does code 0 (some 0) a := by
  constructor
  intro image args hi ha cd pre
  have len : args.length = 0 := Eq.symm ha
  rw [List.length_eq_zero_iff.mp hi,List.length_eq_zero_iff.mp len,List.append_nil,List.append_nil]
  exact Procedure.ArrayCall.Local.Plan.runs (a := a) rfl same v ok calls pre

/-- Parents precede their children in the text. Schedule independent
    kernel checks, then link the child theorems in reverse order. -/
def assemble (ns : Name) (code : Ident) : CommandElabM Term := do
  let refs ← liftTermElabM do
    unsafe Term.evalTerm (List (List Nat)) (toTypeExpr (List (List Nat))) (mkCIdent (ns ++ `localRefs))
  let root::children := refs | throwError "missing local root"
  let name (i : Nat) := Name.mkSimple s!"localChild{i}"
  let facts (ids : List Nat) : CommandElabM Term := do
    let mut h ← `(True.intro)
    for i in ids.reverse do
      let proven := mkIdent (name i ++ `proven)
      let valid := mkIdent (name i ++ `valid)
      h ← `(And.intro $proven (And.intro $valid $h))
    return h
  for i in (List.range children.length).reverse do
    let c := mkCIdent (ns ++ name i)
    let route := mkCIdent (ns ++ .mkSimple s!"localRoute{i}")
    let words ← checked (name i ++ `words) (← `(upper ($c).nodes ($c).words))
    let steps ← checked (name i ++ `steps) (← `(childCheck $c $code $route))
    let valid := mkIdent (name i ++ `valid)
    let proven := mkIdent (name i ++ `proven)
    Resume.glue (← `(theorem $valid : Valid ($c).nodes ($c).words := upper_ok $words))
    let some ids := children[i]? | throwError "missing local route"
    Resume.glue (← `(theorem $proven : Proven $c $code := child_ok $steps $(← facts ids)))
  facts root

end LocalProof

/-- `bytecode`, from a proof that `code`, the bytes of `account`, does what
    the entry of `src` says. -/
private def addClaims (src : Name) (source account l : Ident) (large : Bool) (does : Term) : CommandElabM Unit := do
  let bytecode := mkIdent `bytecode
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  -- What is stated names the code itself.
  let claim (of proof : Term) : CommandElabM Term :=
    if large then `(at_code (P := $of) $(mkIdent `codeListed) $proof) else return proof
  let runtime := account
  let words ← liftTermElabM <| runWords (src ++ `stdCore)
  let some c ← liftTermElabM <| runImage (src ++ `stdCore) | do
    if let some n := words then
      elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
          (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ data) :
          Runs cd pre ($runtime ++ data) ($source cd pre) :=
        $(← claim (← `(fun c => cd.chain.codeAt (cd.self % 2^160) = c ++ data → Runs cd pre (c ++ data) ($source cd pre)))
          (← `(fun own => segmentedData $eq $does rfl (by decide +kernel) data size cd pre own))) own))
    else
      elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
          Runs cd pre $runtime ($source cd pre) :=
        $(← claim (← `(fun c => Runs cd pre c ($source cd pre)))
          (← `(segmented $eq $does rfl (by decide +kernel) cd pre)))))
  let image := mkIdent (`_root_ ++ c)
  let size := mkIdent `imageSize
  elabCommand (← `(theorem $size : ($image).length = ($l).image := by decide +kernel))
  if let some n := words then
    elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
        (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ $image ++ data) :
        Runs cd pre ($runtime ++ $image ++ data) ($source cd pre) :=
      $(← claim (← `(fun c => cd.chain.codeAt (cd.self % 2^160) = c ++ $image ++ data →
          Runs cd pre (c ++ $image ++ data) ($source cd pre)))
        (← `(fun own => segmentedBoth $eq $does $size (by decide +kernel) data size cd pre own))) own))
  else
    elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
        Runs cd pre ($runtime ++ $image) ($source cd pre) :=
      $(← claim (← `(fun c => Runs cd pre (c ++ $image) ($source cd pre)))
        (← `(segmentedImage $eq $does $size (by decide +kernel) cd pre)))))

syntax nameList := " [" ident,* "]"

/-- `tx_segments entry code witness cuts states [names]` proves `bytecode`, a
    block at a time. The names are those of the arms, and without the list
    `blockNames`. The blocks are what the witness has as `blocks`, or the entry
    as one. With `asks` in the witness the methods are asked for in that order,
    by `Regional`'s `asked`, and with `regions` the entry is its `shared`. `under`
    says where its buffers start at least. The names are in the order of the source for either. -/
elab "tx_segments " source:ident runtime:ident w:ident l:ident states:ident names:(nameList)? : command => Read.withRoom (serial := true) <| Resume.upTo do
  if ← Resume.checkShard then return
  unless ← Resume.missing `bytecode do throwErrorAt source "a module imported here has stated bytecode already"
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  Read.finishLink src
  let given : Option (Array Ident) := names.map fun xs => xs.raw[1].getSepArgs.map (⟨·⟩)
  let ids := #[source,runtime,w,l,states]
  let resolved ← ids.mapM fun x => liftCoreM <| realizeGlobalConstNoOverloadWithInfo x
  let args := resolved ++ ids.map (·.getId) ++
    (match given with | none => #[] | some xs => #[`labels] ++ xs.map (·.getId))
  let beside := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w).getPrefix
  -- Returning accounts replay their own saved paths and bind the deployed
  -- addresses and input bound in addDeployedClaim.
  let env ← getEnv
  unless env.contains (beside ++ `arrayPlan) || env.contains (beside ++ `mixedPlan) || env.contains (beside ++ `deployment) do
    if let some (large,proof) ← Resume.joinProof args then
      return ← addClaims src source runtime l large proof
  let read := src ++ `read
  let value : CommandElabM Entry := liftTermElabM <| Read.entryValue read
  let asked : Option (Sharing.Known × Asking.Asks) ← if !(← getEnv).contains (beside ++ `asks) then pure none else do
    let t ← liftTermElabM do unsafe Term.evalTerm Asking.Asks (mkConst ``Asking.Asks) (mkCIdent (beside ++ `asks))
    let body ← liftTermElabM do unsafe Term.evalTerm Arms (mkConst ``Arms) (mkCIdent (src ++ `ap))
    let (n,first) ← liftTermElabM do
      unsafe Term.evalTerm (Nat × Bool) (toTypeExpr (Nat × Bool)) (← `(table_of% $(mkCIdent src)))
    let a ← value
    match lowerMany body >>= fun (_,g) => Asking.arrange a g first n t with
    | .error e => throwErrorAt source "the order of {src}: {e}"
    | .ok r => pure (some (← Sharing.addAsked read a r ((← forced).getD portion),t))
  let start := (asked.map (·.1.name)).getD read
  let (entry,split) ← if let some shared ← sharedFrames then pure (shared.entry,none)
    else if !(← getEnv).contains (beside ++ `regions) then do
      let under ← if !(← getEnv).contains (beside ++ `under) then pure [] else liftTermElabM do
        unsafe Term.evalTerm (List Nat) (toTypeExpr (List Nat)) (mkCIdent (beside ++ `under))
      pure (← addEntry (mkIdent (`_root_ ++ start)) (asked.map (·.1.value)) (under := under),none)
    else do
      let r ← liftTermElabM do unsafe Term.evalTerm Sharing.Regions (mkConst ``Sharing.Regions) (mkCIdent (beside ++ `regions))
      addRegion start (← match asked with | some (x,_) => pure x.value | none => value) r
  let deployed : Option Procedure.Plan ← if !(← getEnv).contains (beside ++ `deployment) then pure none else
    liftTermElabM do unsafe some <$> Term.evalTerm Procedure.Plan (mkConst ``Procedure.Plan) (mkCIdent (beside ++ `deployment))
  let entry ← match deployed with
    | none => pure entry
    | some plan => do
      unless split.isNone && asked.isNone && entry.value.body.methods.isEmpty && !plan.calls.isEmpty &&
          plan.cuts.length == plan.calls.length do
        throwError "expected a raw procedure entry"
      let here ← getCurrNamespace
      let b ← Sharing.addFrame read ⟨here ++ entry.name.getId,entry.value,some entry.same⟩ plan.extra ((← forced).getD portion)
      pure (⟨mkIdent b.name,mkIdent `framedSame,b.value,false,some (b.name ++ `graph,b.name ++ `valid)⟩ : CheckedEntry)
  let marks := entry.name
  -- The blocks go on from several places with a fallback that is there once.
  let entry ← if !entry.value.body.shut then pure entry else do
    let (opened,opens) := (mkIdent `opened,mkIdent `openedSame)
    elabCommand (← if entry.runs then `(def $opened : Entry := ($(entry.name)).opened)
      else `(noncomputable def $opened : Entry := ($(entry.name)).opened))
    Resume.glue (← `(theorem $opens : ($opened).Same $(mkIdent (`_root_ ++ start)) := fun image args =>
      (Entry.opened_same (a := $(entry.name)) (by decide +kernel) image args).trans ($(entry.same) image args)))
    pure {entry with name := opened, same := opens}
  let entry ← match asked.bind (·.1.same) with
    | none => pure entry
    | some before => do
      let same := mkIdent `sourceSame
      Resume.glue (← `(theorem $same : ($(entry.name)).Same $(mkCIdent read) := fun image args =>
        ($(entry.same) image args).trans ($before image args)))
      pure {entry with same}
  let (body,flow) := (entry.name,entry.value.body)
  let count := flow.methods.length
  let labels ← match given,asked with
    | some xs,_ => pure xs
    | none,some (_,t) => orderedNames source src t flow none
    | none,none => blockNames source src flow
  -- Before any proof, which would only say that two numbers differ.
  if labels.size != count then
    let at_ : Syntax := (names.map (·.raw)).getD source
    throwErrorAt at_ "{src} has {count} blocks to name and {labels.size} names. Leave the list out, or name the blocks: one for each method in the order of the table, and one more for each way to go on after a call"
  if let some x := labels.find? fun x => 1 < labels.toList.countP (·.getId == x.getId) then
    throwErrorAt x "two blocks are named {x.getId}"
  let labels ← match given,asked with
    | some _,some (_,t) => orderedNames source src t flow labels
    | _,_ => pure labels
  let witness ← liftTermElabM do unsafe Term.evalTerm Witness (mkConst ``Witness) w
  let tables ← addUpper `program.entry (← `(($(entry.name)).nodes)) entry.value.nodes w witness entry.graph
  elabCommand (← `(example : ($marks).body.methods.length = $(quote labels.size) ∧
      ($states).length = $(quote labels.size) := by decide +kernel))
  -- The parts of a large entry read the bytes from a list written out: the
  -- number that a code is costs the more to cut the longer it is.
  let large ← entry.value.large
  let account := runtime
  let runtime ← if let some shared ← sharedFrames then pure shared.code else if large then addBytes runtime else pure runtime
  let mixed := beside ++ `mixedPlan
  if (← getEnv).contains mixed then
    unless deployed.isNone && split.isNone && asked.isNone && count == 0 do
      throwError "expected an array caller with local and remote sites"
    let plan := mkCIdent mixed
    let paths := mkCIdent (beside ++ `mixedRoutes)
    let frames ← liftTermElabM do
      unsafe Term.evalTerm Procedure.ArrayCall.Plan (mkConst ``Procedure.ArrayCall.Plan) plan
    let calls ← LocalProof.assemble beside runtime
    let path ← checked `program.entry.mixedCheck (← `(($plan).mixed $paths $(entry.name) $w $l $runtime))
    let mut pins ← `(True.intro)
    for i in (List.range frames.calls.length).reverse do
      let interval := mkCIdent (beside ++ .mkSimple s!"interval{i}")
      let pin := mkIdent (.mkSimple s!"pin{i}")
      let words ← checked (.mkSimple s!"remoteWords{i}") (← `(upper ($interval).site.nodes ($interval).site.words))
      pins ← `(And.intro (upper_ok $words) (And.intro $pin $pins))
    let proof ← `(fun eq => Procedure.ArrayCall.Plan.runsMixed (plan := $plan) (paths := $paths)
      eq $(entry.same) $(mkIdent `upperCheck) $calls $path $pins $(mkIdent `real) $(mkIdent `room))
    return ← addDeployedClaim (frames.calls.map fun c => (c.site.addr,0)) frames.largest src source account large proof
  let locals := beside ++ `localPlan
  if (← getEnv).contains locals then
    unless deployed.isNone && split.isNone && asked.isNone && count == 0 do
      throwError "expected a raw local caller"
    let calls ← LocalProof.assemble beside runtime
    let plan := mkCIdent locals
    let path ← checked `program.entry.localCheck (← `(($plan).check $(entry.name) $w $l $runtime))
    let proof ← `(LocalProof.does (plan := $plan) $(entry.same) $(mkIdent `upperCheck) $path $calls)
    if ← Resume.partly then
      Resume.finish args large proof
      Resume.stop
    return ← addClaims src source account l large proof
  let array := beside ++ `arrayPlan
  if (← getEnv).contains array then
    unless deployed.isNone && split.isNone && asked.isNone && count == 0 do
      throwError "expected a raw array caller"
    let name := mkCIdent array
    let plan ← liftTermElabM do
      unsafe Term.evalTerm Procedure.ArrayCall.Plan (mkConst ``Procedure.ArrayCall.Plan) name
    let valid := mkIdent `program.entry.arrayCheck
    let mut pins ← `(True.intro)
    let mut calls ← `([])
    for i in (List.range plan.calls.length).reverse do
      let owner := childOwner i
      let interval := mkIdent (owner ++ `interval)
      calls ← `($interval :: $calls)
      let words := mkIdent (owner ++ `upperCheck)
      let pin := mkIdent (.mkSimple s!"pin{i}")
      let listed := mkIdent (owner ++ `codeListed)
      pins ← `(And.intro $words (And.intro (Eq.trans $pin (Eq.symm $listed)) $pins))
    let indexed := mkIdent `program.entry.indexed
    unless ← Resume.fanout do
      elabCommand (← `(noncomputable def $indexed : Procedure.ArrayCall.Plan := {$name with calls := $calls}))
    withTables tables <| arrayPaths name plan entry w l runtime witness (← evalBytes account) valid
    let name := indexed
    let proof ← `(fun eq => Procedure.ArrayCall.Plan.runs (plan := $name) eq $(entry.same)
      $(mkIdent `upperCheck) $valid $pins $(mkIdent `real) $(mkIdent `room))
    return ← addDeployedClaim (plan.calls.map fun c => (c.site.addr,0)) plan.largest src source account large proof
  let blocks := beside ++ `blocks
  let xs ← if !(← getEnv).contains blocks then pure [(.stop,{entry := cut 0 []})] else liftTermElabM do
    let type := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Exit) (mkConst ``Info)
    unsafe Term.evalTerm (List (Exit × Info)) (mkApp (mkConst ``List [0]) type) (mkCIdent blocks)
  let proof ← withTables (if entry.value.body.buffered then tables else none) <|
    addBlocks entry w l runtime labels witness (← evalBytes account) xs split deployed
  if let some plan := deployed then addDeployedClaim plan.accounts plan.largest src source account large proof
  else if ← Resume.partly then
    Resume.finish args large proof
    Resume.stop
  else addClaims src source account l large proof

end Tarn.Tx.DAG
