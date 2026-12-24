/- Each cut proves its body for every incoming environment and store.
   Only previously checked cuts can discharge a nested method edge. -/
import Tarn.Tx.Reader
import Tarn.Tx.TidyProof
import Tarn.Tx.Parts
import Tarn.Tx.Follows
import Lean

namespace Tarn.Tx.DAG
open Lean Elab Command

def armAt (a : Entry) (states : List Tarn.Kernel.CState) (i : Nat) : Arm :=
  (a.body.methods.getD i .pass, states.getD i (cut 0 []))

def Checked (g : Nodes) (w : Witness) (code : List Nat) (image : Nat) (arms : List Arm) : Prop :=
  Valid g w → ∀ cd (ex : Extra), ex.image.length = image →
    ∀ a ∈ arms, ∀ z k, Resume w.low code cd ex a.2 z (a.1.run g cd ex k)

theorem addArm {g w l code a} {as : List Arm}
    (h : checkWith (some as) g w l code (Prod.fst a) (Prod.snd a) none = true)
    (hs : Checked g w code l.image as) : Checked g w code l.image (a :: as) := by
  intro v cd ex size b hb
  rcases List.mem_cons.mp hb with rfl | mem
  · intro z k
    exact checkWith_ok v cd ex size (by rintro _ ⟨⟩ a ha d; exact hs v cd {ex with ret := d} size a ha)
      _ _ none z k h (by simp)
  · exact hs v cd ex size b mem

/-- The check is of `b`, a simpler entry that runs as `a` does. -/
theorem segmentedWith {a b : Entry} {w l code arms} (same : b.Same a)
    (v : Valid b.nodes w) (hs : Checked b.nodes w code l.image arms)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true) : Does code l.image a := by
  refine ⟨fun image args size cd pre => ?_⟩
  rw [← same]
  exact checkWith_ok v cd ⟨[],image,args⟩ size
    (by rintro _ ⟨⟩ a ha d; exact hs v cd ⟨d,image,args⟩ size a ha)
    _ _ none (fun _ => True) (fun _ _ => .halts) h (by simp) Tarn.Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,Tarn.Kernel.memOk_nil' _⟩

theorem segmented {a : Entry} {src code m} (eq : src = a.run) (does : Does code m a) (size : m = 0)
    (cd pre) : Runs cd pre code (src cd pre) := by
  subst src
  have run := does.runs [] [] size.symm cd pre
  rwa [List.append_nil,List.append_nil] at run

/-- With immutable words after the code. The account's own code is what
    the source reads them from. -/
theorem segmentedData {a : Entry} {src code m n} (eq : src = a.runData n) (does : Does code m a) (size : m = 0)
    (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data) :
    Runs cd pre (code ++ data) (src cd pre) := by
  subst src
  have run := does.runs [] data size.symm cd pre
  unfold Entry.runData
  rwa [ownData_eq words own]

/-- With the image that the entry's creations run after the code. -/
theorem segmentedImage {a : Entry} {src code m image} (eq : src = a.runWith image []) (does : Does code m a)
    (size : image.length = m) (cd pre) : Runs cd pre (code ++ image) (src cd pre) := by
  subst src
  have run := does.runs image [] size cd pre
  rwa [List.append_nil] at run

/-- With both: the image and then the immutable words. -/
theorem segmentedBoth {a : Entry} {src code m image n} (eq : src = a.runBoth image n) (does : Does code m a)
    (size : image.length = m) (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ image ++ data) :
    Runs cd pre (code ++ image ++ data) (src cd pre) := by
  subst src
  have run := does.runs image data size cd pre
  unfold Entry.runBoth
  rwa [ownData_eq words own,List.append_assoc]

deriving instance ToExpr for Plan
deriving instance ToExpr for Tidy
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
deriving instance ToExpr for Exit
deriving instance ToExpr for Block
deriving instance ToExpr for Info

initialize registerTraceClass `Tarn.segments

register_option tarn.parts : Nat := {
  defValue := 0
  descr := "check an entry of any size as a large one, in parts of this many instructions and without code, to test that path"
}

/-- What `tarn.parts` asks for, if it is set. -/
private def forced : CommandElabM (Option Nat) := do
  let n := tarn.parts.get (← getOptions)
  return if n == 0 then none else some n

/-- Define `id : type` as `x`, written out. `run` compiles it too, for the
    files that evaluate it. No proof does, and one too deep for the compiler
    stays without code: `trace.Tarn.segments` says why. Returns whether it
    has some. -/
private def addLiteral (id : Ident) (type x : Expr) (run := false) : CommandElabM Bool := do
  let name := (← getCurrNamespace) ++ id.getId
  let value := ShareCommon.shareCommon x
  let decl := .defnDecl {name, levelParams := [], type, value, hints := .regular 0, safety := .safe}
  liftTermElabM <| addDecl decl
  unless run && (← forced).isNone do return false
  try
    liftTermElabM <| compileDecl decl
    return true
  catch e =>
    trace[Tarn.segments] "{name} has no code: {e.toMessageData}"
    return false

/-- The flows that `alongside` splits `p` into. -/
private def Flow.split : Flow → List Flow
  | .choose _ p q => p :: q.split
  | p => [p]

/-- How many steps the arms of one declaration have, unless one arm has more.
    What a check builds of the whole entry (the tries, the code up to
    a span) is built again for each declaration, and the kernel keeps
    what it computes until one ends. -/
private def portion := 80

/-- Cut `sizes` into runs of about a `portion`: the length of each. -/
private def portions (sizes : List Nat) (portion := portion) : List Nat :=
  let rec go : List Nat → Nat → Nat → List Nat
    | [],n,_ => cond (n == 0) [] [n]
    | x::xs,n,sum => if n != 0 && sum + x > portion then n :: go xs 1 x else go xs (n+1) (sum+x)
  go sizes 0 0

/-- How many nodes or facts one declaration checks. -/
private def stretch := 512

/-- The same for the facts of a large entry. One is checked in a frame of
    all words before it. -/
private def factStretch := 96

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

/-- That `tidied` does what `fused` does: a declaration for each side of a
    `choose` that has more than a `portion`. -/
private partial def followed (m t fused tidied : Ident) (p : Flow) : CommandElabM Term := do
  let count ← IO.mkRef 0
  let limit := (← forced).getD portion
  let check (type : Term) : CommandElabM Term := do
    let i ← count.modifyGet fun i => (i,i+1)
    let name := mkIdent (.mkSimple s!"tidyCheck{i}")
    elabCommand (← `(theorem $name : $type = true := by decide +kernel))
    return name
  let rec go (p : Flow) (a pl st b : Term) : CommandElabM Term := do
    match p with
    | .choose _ x y =>
      if p.steps ≤ limit then return ← check (← `(follow $m (.turn [] []) $a $pl $st $b))
      let test ← check (← `(($m).forks $st $pl $a $b))
      let side (p : Flow) (yes : Term) := do
        go p (← `(($a).onto $yes)) (← `(($pl).side $yes)) (← `(($m).side $yes $a $pl $st)) (← `(($b).onto $yes))
      `(follow_fork $test $(← side x (← `(true))) $(← side y (← `(false))))
    | _ => check (← `(follow $m (.turn [] []) $a $pl $st $b))
  go p (← `(($fused).body)) (← `(($t).plan)) (← `({})) (← `(($tidied).body))

/-- The entry that is checked in place of `read`, and that it runs as `read`
    does. `fused` is what `fuse` leaves. `tidied` is the simpler one that is
    compared with it, where there is one. -/
def addEntry (read : Ident) : CommandElabM CheckedEntry := do
  let (fused,fuses) := (mkIdent `fused,mkIdent `fuses)
  let source ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo read
  let a ← liftTermElabM do unsafe Term.evalTerm Entry (mkConst ``Entry) read
  let body := a.fuse.body
  let runs ← addLiteral fused (mkConst ``Entry)
    (mkApp2 (mkConst ``Entry.mk) (mkApp (mkConst ``Entry.nodes) (mkConst source)) (toExpr body)) (run := true)
  -- The reader has checked the trie of a large entry already.
  let env ← getEnv
  let origin := match env.find? source with
    | some (.defnInfo {value := .const c _, ..}) => c
    | _ => source
  let known := (← a.large) && env.contains (origin ++ `graph) && env.contains (origin ++ `valid)
  let valid := mkCIdent (origin ++ `valid)
  let names := mkIdent `fusedNamed
  if known then
    elabCommand (← `(theorem $names : named 0 ($read).nodes = true := by decide +kernel))
    elabCommand (← `(theorem $fuses : ($fused).Same $read :=
      fused_with (p := ($fused).body) $valid $names (by decide +kernel)))
  else
    elabCommand (← `(theorem $fuses : ($fused).Same $read :=
      fused_same (fuse_of_body (p := ($fused).body) (by decide +kernel))))
  let .ok r := Tidying.find a | return ⟨fused,fuses,⟨a.nodes,body⟩,runs,if known then some (origin ++ `graph,origin ++ `valid) else none⟩
  let (tidied,tidies,tidy) := (mkIdent `tidied,mkIdent `tidies,mkIdent `tidy)
  let runs ← addLiteral tidied (mkConst ``Entry) (toExpr r.entry) (run := true)
  let entry : CheckedEntry := {name := tidied, same := tidies, value := r.entry, runs}
  discard <| addLiteral tidy (mkConst ``Tidy) (toExpr r.tidy) (run := true)
  let here ← getCurrNamespace
  if known then
    let (graph',valid') := (mkIdent `tidiedGraph,mkIdent `tidiedValid)
    let nodes := r.entry.nodes
    discard <| addLiteral graph' (mkConst ``Graph) (toExpr (Graph.mk (index nodes) nodes.length))
    liftTermElabM <| Read.addValid (here ++ `tidiedValid) (mkApp (mkConst ``Entry.nodes) (mkConst (here ++ `tidied)))
      (mkConst (here ++ `tidiedGraph)) nodes.length
    let both := mkIdent `tidyMatch
    let m := r.tidy.paired a r.entry
    let ctx (x : Name) := mkApp (mkConst ``Graph.bare) (mkConst x)
    discard <| addLiteral both (mkConst ``Match)
      (mkApp4 (mkConst ``Match.mk) (ctx (origin ++ `graph)) (ctx (here ++ `tidiedGraph)) (toExpr m.to) (toExpr m.bits))
    let proof ← followed both tidy fused tidied body
    let fits := mkIdent `tidyFits
    elabCommand (← `(theorem $fits : ($both).fits $fused $tidied = true :=
      fits_of (a := $fused) (b := $tidied) $valid $valid' $names (by decide +kernel)))
    elabCommand (← `(theorem $tidies : ($tidied).Same $read := fun image args =>
      (same_follow (a := $fused) (b := $tidied) $both $tidy $fits $proof image args).trans ($fuses image args)))
    return {entry with graph := some (here ++ `tidiedGraph,here ++ `tidiedValid)}
  let groups := portions (r.entry.body.split.map Flow.steps)
  if groups.length ≤ 1 then
    elabCommand (← `(theorem $tidies : ($tidied).Same $read :=
      tidy_same $fuses (t := $tidy) (by decide +kernel)))
    return entry
  -- An arm of the table at a time, from the last on.
  let both := mkIdent `tidyMatch
  discard <| addLiteral both (mkConst ``Match) (toExpr (r.tidy.paired a r.entry))
  let mut lo := groups.sum
  let mut proof : Option Term := none
  for n in groups.reverse, i in [0:groups.length] do
    lo := lo - n
    let name := mkIdent (.mkSimple s!"tidyCheck{groups.length - 1 - i}")
    match proof with
    | none => elabCommand (← `(theorem $name : ((($both).arms $tidy $fused $tidied).drop $(quote lo)).all id = true := by decide +kernel))
              proof := some name
    | some p => elabCommand (← `(theorem $name : (((($both).arms $tidy $fused $tidied).drop $(quote lo)).take $(quote n)).all id = true := by
                  decide +kernel))
                proof := some (← `(all_drop (lo := $(quote lo)) $(quote n) $name $p))
  let fits := mkIdent `tidyFits
  elabCommand (← `(theorem $fits : ($both).fits $fused $tidied = true := by decide +kernel))
  elabCommand (← `(theorem $tidies : ($tidied).Same $read := fun image args =>
    (same_of $both $tidy $fits $(proof.get!) image args).trans ($fuses image args)))
  return entry

/-- `addEntry` for a constructor: the entry and the theorem. -/
def addFused (read : Ident) : CommandElabM (Ident × Ident) := do
  let entry ← addEntry read
  return (entry.name,entry.same)

/-- The simpler entry alone: `tidied`, or `fused`, with why it runs the same. -/
elab "tx_tidied " read:ident : command => discard (addFused read)

/-- `upperCheck`, whole or from stretches. -/
private def addUpper (entry : CheckedEntry) (w : Ident) (witness : Witness) : CommandElabM Unit := do
  let body := entry.name
  let upperProof := mkIdent `upperCheck
  let t := witness.tries entry.value.nodes
  let facts := witness.facts.length
  let nodes := t.src.size
  if max nodes facts ≤ stretch && (← forced).isNone then
    return ← elabCommand (← `(theorem $upperProof : Valid ($body).nodes $w := upper_ok (by decide +kernel)))
  let tries := mkIdent `tries
  let literal := toExpr t
  discard <| addLiteral tries (mkConst ``Tries) <| match entry.graph with
    | some (x,_) => mkAppN literal.getAppFn (literal.getAppArgs.set! 0 (mkConst x))
    | none => literal
  let whole (kind : Name) (what : Term) (size : Nat) (stretch := stretch) : CommandElabM Term := do
    let mut proof : Option Term := none
    for i in [0:(size + stretch - 1) / stretch] do
      let name := mkIdent (.mkSimple s!"{kind}Check{i}")
      let lo := i*stretch
      let n := min stretch (size-lo)
      elabCommand (← `(theorem $name : ($what).ok $tries $w $(quote lo) $(quote n) = true := by decide +kernel))
      proof := some (← match proof with
        | none => `($name)
        | some p => `(Stretch.join (lo := 0) (m := $(quote lo)) (n := $(quote n)) _ $p $name))
    return proof.getD (← `(rfl))
  let rewrite ← whole `rewrite (← `(Stretch.rewrite)) nodes
  let ofFacts ← whole `facts (← `(Stretch.facts)) facts (if ← entry.value.large then factStretch else stretch)
  let paired ← whole `pairs (← `(Stretch.pairs $(quote facts))) nodes
  let part (name : Name) (type : Term) : CommandElabM Term := do
    let id := mkIdent name
    elabCommand (← `(theorem $id : $type = true := by decide +kernel))
    return id
  let given ← match entry.graph with
    | some (_,valid) => `($(mkCIdent valid))
    | none => part `srcGraph (← `(Kernel.graphOk ($body).nodes ($tries).src.nodes ($tries).src.size))
  let holds (name : Name) (side graph : Name) (size : Nat) : CommandElabM Term := do
    let here ← getCurrNamespace
    let w ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w
    liftTermElabM <| Read.addValid (here ++ name) (mkApp (mkConst side) (mkConst w))
      (mkApp (mkConst graph) (mkConst (here ++ `tries))) size
    return mkIdent name
  let middle ← holds `midGraph ``Witness.mid ``Tries.mid t.mid.size
  let lower ← holds `lowGraph ``Witness.low ``Tries.low t.low.size
  let ids := mkIdent `idsIndex
  elabCommand (← `(kernel_rfl $ids : index ($w).ids = ($tries).ids))
  elabCommand (← `(theorem $upperProof : Valid ($body).nodes $w :=
    valid_of $tries (n := $(quote nodes)) (m := $(quote facts)) (by decide +kernel) $given $middle $lower $ids
      $rewrite $ofFacts $paired))

/-- The bytes of a code. -/
private def evalBytes (code : Ident) : CommandElabM (List Nat) :=
  liftTermElabM do unsafe Term.evalTerm (List Nat) (toTypeExpr (List Nat)) code

/-- `codeList`, the bytes of `code` written out, and `codeListed`, that they
    are the same. A constant has 256 of them, since the kernel goes down
    a long list by recursion. -/
private def addBytes (code : Ident) : CommandElabM Ident := do
  let bytes ← evalBytes code
  let here ← getCurrNamespace
  let count := (bytes.length + 255) / 256
  let name (i : Nat) : Name := cond (i == 0) `codeList (.mkSimple s!"codeList{i}")
  for i in (List.range count).reverse do
    let rest := if i+1 == count then toExpr ([] : List Nat) else mkConst (here ++ name (i+1))
    let some_ := ((bytes.drop (256*i)).take 256).foldr (fun b t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit b) t) rest
    discard <| addLiteral (mkIdent (name i)) (toTypeExpr (List Nat)) some_
  let list := mkIdent `codeList
  elabCommand (← `(kernel_rfl $(mkIdent `codeListed) : $list = $code))
  return list

/-- What the checks of an entry's flows share. -/
private structure Shared where
  arms : Term
  entry : Ident
  witness : Ident
  layout : Ident
  code : Ident

/-- The check of `p` from `s` as a term, with a declaration `<name>Part<i>`
    for each of the parts found, or whole where there are none. -/
private def addParts (name : Name) (a : Shared) (p fs s goal : Term) (found : Option Part) : CommandElabM Term := do
  let count ← IO.mkRef 0
  let fresh (kind : String) : CommandElabM Ident := do
    return mkIdent (name.appendAfter s!"{kind}{← count.modifyGet fun i => (i,i+1)}")
  let part (type : Term) : CommandElabM Term := do
    let id ← fresh "Part"
    elabCommand (← `(theorem $id : $type = true := by decide +kernel))
    return id
  let spot (x : Spot) : CommandElabM Term := do
    let id ← fresh "At"
    discard <| addLiteral id (mkConst ``Spot) (toExpr x)
    return id
  let (g,w,l,code,arms) := (← `(($(a.entry)).nodes),a.witness,a.layout,a.code,a.arms)
  let rec go (p fs s goal : Term) : Part → CommandElabM Term
    | .whole => do part (← `(checkFrom $arms $g $w $l $code $p $fs $s $goal))
    | .walk ds x rest => do
      let at_ ← spot x
      let way : Term ← ds.foldrM (fun d t => do `($(if d then mkCIdent ``true else mkCIdent ``false) :: $t)) (← `([]))
      let first ← part (← `(walked $arms $g $w $l $code $goal $way $p $fs $s $at_))
      `(walked_ok $first $(← go (← `(($p).past $way)) (← `(($at_).1)) (← `(($at_).2)) goal rest))
    | .fork x y yes no => do
      let (u,v) := (← spot x,← spot y)
      let first ← part (← `(forked $g $w $l $code $p $fs $s $u $v))
      `(forked_ok $first $(← go (← `(($p).onto true)) (← `(($u).1)) (← `(($u).2)) goal yes)
        $(← go (← `(($p).onto false)) (← `(($v).1)) (← `(($v).2)) goal no))
    | .meet x y z yes no rest => do
      let (u,v,j) := (← spot x,← spot y,← spot z)
      let first ← part (← `(meets $g $w $l $code $p $fs $s $u $v $j))
      let meet ← `(some ($j).2)
      `(meets_ok $first $(← go (← `(($p).arm true)) (← `(($u).1)) (← `(($u).2)) meet yes)
        $(← go (← `(($p).arm false)) (← `(($v).1)) (← `(($v).2)) meet no)
        $(← go (← `(($p).onto true)) (← `(($j).1)) (← `(($j).2)) goal rest))
  match found with
  | none | some .whole => `(by decide +kernel)
  | some x => go p fs s goal x

/-- The arms inside the method `m`, in the order of `Flow.methods`. -/
private def innerNames (m : String) (p : Flow) : List String :=
  (List.range p.methods.length).map fun i => s!"{m}{i+1}"

/-- What the choices of a table lead to: a method and what is asked for after
    it, or two halves. -/
private inductive Doors where
  | last (method : String)
  | next (method : String) (rest : Doors)
  | halves (low high : Doors)

private def Doors.each : List String → Option Doors
  | [] => none
  | [m] => some (.last m)
  | m::ms => (.next m ·) <$> each ms

private def Doors.after (first : List String) (rest : Doors) : Doors := first.foldr .next rest

private def Doors.of : External.Search → Option Doors
  | .leaf ms => Doors.each (ms.toList.map (·.getString!))
  | .fork _ a b => return .halves (← of a) (← of b)

/-- The names of the arms of `p`, whose choices lead to `doors`: those of
    `Flow.methods`, in its order, which need not be the order of the table. -/
private def doorNames (p : Flow) (doors : Doors) : Option (List String) :=
  match p,doors with
  | .choose _ (.method a) b,.next m ds => (m :: innerNames m a ++ ·) <$> doorNames b ds
  | .choose _ a b,.next m ds => (innerNames m a ++ ·) <$> doorNames b ds
  | .choose _ a b,.halves low high => return (← doorNames a low) ++ (← doorNames b high)
  | .method a,.last m => some (m :: innerNames m a)
  | .choose .., .last m => some (innerNames m p)
  | .require _ _ q,ds | .read _ _ q,ds | .arg _ _ q,ds => doorNames q ds
  | _,.last m => some (innerNames m p)
  | _,_ => none

/-- The names of the arms where `tx_segments` gives none: an arm of the table
    has its method's name, `receive` or `fallback`, and the arms inside
    one, after calls, are `<method>1`, `<method>2` and so on. -/
private def armNames (at_ : Syntax) (src : Name) (body : Flow) : CommandElabM (Array Ident) := do
  if body.methods.isEmpty then return #[]
  let env ← getEnv
  let ask := "name the arms: `states [..]`"
  let some (_,ms) := (External.tables.getState env).find? (·.1 == src)
    | throwErrorAt at_ "{src} has no table of methods to name its arms by, {ask}"
  let (receive,fallback) := (((External.doors.getState env).find? (·.1 == src)).map (·.2)).getD (false,false)
  let table := cond receive ["receive"] [] ++ ms.toList.map (·.getString!) ++ cond fallback ["fallback"] []
  let doors := match (External.searches.getState env).find? (·.1 == src) with
    | none => Doors.each table
    | some (_,k,s) => Doors.after (table.take (k + cond receive 1 0)) <$> Doors.of s
  let some names := doors.bind (doorNames body)
    | throwErrorAt at_ "the arms of {src} are not one for each of {table}, {ask}"
  if let some x := names.find? fun x => 1 < names.count x then
    throwErrorAt at_ "two arms of {src} would be {x}, {ask}"
  return names.toArray.map fun x => mkIdent (.mkSimple x)

/-- How many methods the table of an entry asks for one after another, where
    `hybrid` could find them by halves: 0 without a table, with a `fallback`
    and where it is hybrid. -/
elab "linear_methods% " f:ident : term => do
  let src ← realizeGlobalConstNoOverloadWithInfo f
  let env ← getEnv
  let mine {α : Type} (xs : Array (Name × α)) := (xs.find? (·.1 == src)).map (·.2)
  if (mine (External.searches.getState env)).isSome || (mine (External.doors.getState env)).any (·.2) then return toExpr 0
  return toExpr (((mine (External.tables.getState env)).map (·.size)).getD 0)

/-- That `code` does what the entry says, from the blocks `xs` that the witness
    proposes. Their bodies come from the entry, and `blocksFollow` is that they
    are all of it. Several small blocks share a declaration, and the body of a
    large one is checked in parts. -/
private def addBlocks (entry : CheckedEntry) (w l code : Ident) (witness : Witness) (bytes : List Nat)
    (xs : List (Exit × Info)) : CommandElabM Term := do
  let large ← entry.value.large
  let most := (← forced).getD most
  let (bodies,_) := entry.value.body.bodies (xs.map (·.1))
  let blocks := (bodies.zip xs).map fun (p,x,i) => (Block.mk p x,i)
  let n := blocks.length
  let (names,infos) := (mkIdent `program,mkIdent `infos)
  let block (k : Nat) := mkIdent (.mkSimple s!"block{k}")
  let here ← getCurrNamespace
  for (b,_) in blocks, k in [0:n] do discard <| addLiteral (block k) (mkConst ``Block) (toExpr b)
  let type := mkApp (mkConst ``List [0]) (mkConst ``Block)
  discard <| addLiteral names type <| (List.range n).foldr
    (fun k t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Block) (mkConst (here ++ (block k).getId)) t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Block))
  discard <| addLiteral infos (mkApp (mkConst ``Trie) (mkConst ``Info)) (toExpr (index (blocks.reverse.map (·.2))))
  let follow := mkIdent `blocksFollow
  elabCommand (← `(theorem $follow : follows $names $(entry.name) = true := by decide +kernel))
  let g ← `(($(entry.name)).nodes)
  let layout ← liftTermElabM do unsafe Term.evalTerm Layout (mkConst ``Layout) l
  let found := blocks.map fun (b,i) =>
    if large then Found.of most [] entry.value.nodes witness layout bytes i.out b.body i.low i.entry else none
  let costs := if large then found.map (·.elim (most+1) (Found.alone · most)) else blocks.map (·.1.body.steps)
  let mut proofs : Array Term := #[]
  for size in portions costs (if large then most else portion) do
    let from_ := proofs.size
    let check (k : Nat) : CommandElabM Term := `(blockOk $g $w $l $code $infos $(quote (n-1-k)) $(block k))
    if let (1,some (some x)) := (size,found[from_]?) then
      if let (_,i)::_ := blocks.drop from_ then
        unless x.parts matches .whole do
          let name (s : String) := mkIdent (.mkSimple s!"block{from_}{s}")
          let (b,info) := (block from_,name "Info")
          discard <| addLiteral info (mkConst ``Info) (toExpr i)
          elabCommand (← `(kernel_rfl $(name "At") : ($infos).get $(quote (n-1-from_)) = some $info))
          let body ← addParts (name "").getId ⟨← `(none),entry.name,w,l,code⟩
            (← `(($b).body)) (← `(($info).low)) (← `(($info).entry)) (← `(($info).out)) (some x.parts)
          elabCommand (← `(theorem $(name "Check") : $(← check from_) = true :=
            block_of $(name "At") $body (by decide +kernel) (by decide +kernel)))
          proofs := proofs.push (name "Check")
          continue
    let ids := (List.range size).map (from_ + ·)
    let whole := mkIdent (.mkSimple s!"blocksCheck{from_}")
    let all ← ids.dropLast.foldrM (fun k acc => do `($(← check k) && $acc)) (← check (from_+size-1))
    elabCommand (← `(theorem $whole : $all = true := by decide +kernel))
    let mut rest : Term := whole
    for j in [0:size] do
      if j+1 == size then proofs := proofs.push rest else
        proofs := proofs.push (← `((Bool.and_eq_true_iff.mp $rest).1))
        rest ← `((Bool.and_eq_true_iff.mp $rest).2)
  let checked := mkIdent `blocksChecked
  let proof ← proofs.foldrM (fun x t => `(stretch_cons $x $t)) (← `(rfl))
  elabCommand (← `(theorem $checked : stretchOk $g $w $l $code $infos $names $(quote n) = true := $proof))
  let start := mkIdent `blocksStart
  elabCommand (← `(theorem $start : (Program.mk $g $names).starts $infos = true := by decide +kernel))
  `(Program.does (n := $(quote n)) $(entry.same) $(mkIdent `upperCheck) $follow $start (by decide +kernel) $checked)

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
          (← `(fun own => segmentedData $eq $does rfl data size cd pre own))) own))
    else
      elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
          Runs cd pre $runtime ($source cd pre) :=
        $(← claim (← `(fun c => Runs cd pre c ($source cd pre)))
          (← `(segmented $eq $does rfl cd pre)))))
  let image := mkIdent (`_root_ ++ c)
  let size := mkIdent `imageSize
  elabCommand (← `(theorem $size : ($image).length = ($l).image := by decide +kernel))
  if let some n := words then
    elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
        (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ $image ++ data) :
        Runs cd pre ($runtime ++ $image ++ data) ($source cd pre) :=
      $(← claim (← `(fun c => cd.chain.codeAt (cd.self % 2^160) = c ++ $image ++ data →
          Runs cd pre (c ++ $image ++ data) ($source cd pre)))
        (← `(fun own => segmentedBoth $eq $does $size data size cd pre own))) own))
  else
    elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
        Runs cd pre ($runtime ++ $image) ($source cd pre) :=
      $(← claim (← `(fun c => Runs cd pre (c ++ $image) ($source cd pre)))
        (← `(segmentedImage $eq $does $size cd pre)))))

syntax armList := " [" ident,* "]"

/-- `tx_segments entry code witness cuts states [names]` proves `bytecode`, an arm
    of the table at a time. Without the list the names are `armNames`. Where
    `blocks` stands beside the witness, `addBlocks` proves the same. -/
elab "tx_segments " source:ident runtime:ident w:ident l:ident states:ident names:(armList)? : command => Read.withRoom (serial := true) do
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let entry ← addEntry (mkIdent (`_root_ ++ src ++ `read))
  let (body,fuses,flow) := (entry.name,entry.same,entry.value.body)
  let arms := flow.methods.length
  let labels : Array Ident ← match names with
    | some xs => pure (xs.raw[1].getSepArgs.map (⟨·⟩))
    | none => armNames source src flow
  -- Before any proof, which would only say that two numbers differ.
  if labels.size != arms then
    let at_ : Syntax := (names.map (·.raw)).getD source
    let order := if (External.searches.getState (← getEnv)).any (·.1 == src) then "search, the low half first" else "table"
    throwErrorAt at_ "{src} has {arms} arms and {labels.size} names. Leave the list out, or name the arms: one for each method in the order of the {order}, and one more for each way to go on after a call"
  if let some x := labels.find? fun x => 1 < labels.toList.countP (·.getId == x.getId) then
    throwErrorAt x "two arms are named {x.getId}"
  let upperProof := mkIdent `upperCheck
  let witness ← liftTermElabM do unsafe Term.evalTerm Witness (mkConst ``Witness) w
  addUpper entry w witness
  elabCommand (← `(example : ($body).body.methods.length = $(quote labels.size) ∧
      ($states).length = $(quote labels.size) := by decide +kernel))
  -- The parts of a large entry read the bytes from a list written out: the
  -- number that a code is costs the more to cut the longer it is.
  let large ← entry.value.large
  let most := (← forced).getD most
  let account := runtime
  let runtime ← if large then addBytes runtime else pure runtime
  -- Where the witness has blocks they are checked, and not the arms.
  let blocks := (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo w).getPrefix ++ `blocks
  if (← getEnv).contains blocks then
    let xs ← liftTermElabM do
      let type := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Exit) (mkConst ``Info)
      unsafe Term.evalTerm (List (Exit × Info)) (mkApp (mkConst ``List [0]) type) (mkCIdent blocks)
    return ← addClaims src source account l large (← addBlocks entry w l runtime witness (← evalBytes account) xs)
  let parts : List Arm → Flow → Kernel.CState → Option Found ← if !large then pure fun _ _ _ => none else do
    let l ← liftTermElabM do unsafe Term.evalTerm Layout (mkConst ``Layout) l
    let code ← evalBytes account
    pure fun arms p s => Found.of most arms entry.value.nodes witness l code none p [] s
  let given ← if !large then pure [] else liftTermElabM do
    unsafe Term.evalTerm (List Kernel.CState) (toTypeExpr (List Kernel.CState)) states
  let known := flow.methods.zip given
  let mut ids := #[]
  let mut proofs ← `(term| (show Checked ($body).nodes $w $runtime ($l).image [] by simp [Checked]))
  let found := (List.range known.length).map fun i => match known.drop i with
    | (p,s)::arms => parts arms p s
    | [] => none
  let groups := if large then portions (found.reverse.map (·.elim (most+1) (Found.alone · most))) most
    else portions ((flow.methods.map Flow.steps).reverse)
  for n in groups, g in [0:groups.length] do
    -- One declaration checks `n` arms, and each has its part of it.
    let mut checks : Array (Ident × Term) := #[]
    for label in (labels.reverse.extract ids.size (ids.size + n)) do
      let i := quote (labels.size - ids.size - 1)
      let id := mkIdent (label.getId.appendAfter "Arm")
      let proof := mkIdent (label.getId.appendAfter "Check")
      elabCommand (← if entry.runs then `(def $id : Arm := armAt $body $states $i)
        else `(noncomputable def $id : Arm := armAt $body $states $i))
      checks := checks.push (proof,← `(checkWith (some [$ids,*]) ($body).nodes $w $l $runtime ($id).1 ($id).2 none))
      ids := #[id] ++ ids
      proofs ← `(term| addArm (a := $id) $proof $proofs)
    if checks.isEmpty then continue
    if let #[(proof,check)] := checks then
      let (id,later) := (ids[0]!,ids.extract 1 ids.size)
      elabCommand (← `(theorem $proof : $check = true :=
        $(← addParts (labels[labels.size - ids.size]!).getId ⟨← `(some [$later,*]),body,w,l,runtime⟩
          (← `(($id).1)) (← `([])) (← `(($id).2)) (← `(none)) (found[labels.size - ids.size]?.join.map Found.parts))))
    else
      let whole := mkIdent (.mkSimple s!"armsCheck{g}")
      let all ← checks.pop.foldrM (fun (_,c) acc => `($c && $acc)) checks.back!.2
      elabCommand (← `(theorem $whole : $all = true := by decide +kernel))
      let mut rest : Term := whole
      for (proof,check) in checks, j in [0:checks.size] do
        let part ← if j+1 == checks.size then pure rest else `((Bool.and_eq_true_iff.mp $rest).1)
        elabCommand (← `(theorem $proof : $check = true := $part))
        rest ← `((Bool.and_eq_true_iff.mp $rest).2)
  let all := mkIdent `arms
  let checked := mkIdent `checked
  elabCommand (← if entry.runs then `(def $all : List Arm := [$ids,*]) else `(noncomputable def $all : List Arm := [$ids,*]))
  -- No arm can have a name in here.
  let proof ← addParts (`checked ++ `table) ⟨← `(some $all),body,w,l,runtime⟩ (← `(($body).body)) (← `([])) (← `(cut 0 [])) (← `(none))
    ((parts known flow (cut 0 [])).map Found.parts)
  elabCommand (← `(theorem $checked : checkWith (some $all) ($body).nodes $w $l $runtime
      ($body).body (cut 0 []) none = true := $proof))
  addClaims src source account l large (← `(segmentedWith (arms := $all) $fuses $upperProof $proofs $checked))

end Tarn.Tx.DAG
