/- Each cut proves its body for every incoming environment and store.
   Only previously checked cuts can discharge a nested method edge. -/
import Tarn.Tx.Reader
import Tarn.Tx.TidyProof
import Lean

namespace Tarn.Tx.DAG
open Lean Elab Command

def Flow.methods : Flow → List Flow
  | .method p => p :: p.methods
  | .choose _ a b => a.methods ++ b.methods
  | .branch _ a b p => a.methods ++ b.methods ++ p.methods
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .arg _ _ p | .recover _ _ p | .ask _ _ _ p | .look _ _ p
  | .create _ _ _ _ p
  | .code _ _ _ p | .reply _ _ p | .alias _ _ p => p.methods
  | .loop _ a p => a.methods ++ p.methods
  | _ => []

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

/-- The checked instructions run with any image of the given length and any
    arguments after them. The check is of `b`, a simpler entry
    that runs as `a` does. -/
theorem segmentedWith {a b : Entry} {w l code arms} (same : b.Same a)
    (v : Valid b.nodes w) (hs : Checked b.nodes w code l.image arms)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (image args : List Nat) (size : image.length = l.image) (cd pre) :
    Runs cd pre (code ++ (image ++ args)) (a.runWith image args cd pre) := by
  rw [← same]
  exact checkWith_ok v cd ⟨[],image,args⟩ size
    (by rintro _ ⟨⟩ a ha d; exact hs v cd ⟨d,image,args⟩ size a ha)
    _ _ none (fun _ => True) (fun _ _ => .halts) h (by simp) Tarn.Kernel.noEnv pre
    ⟨0,[],fun _ => 0⟩ trivial (fun _ => Nat.zero_lt_succ _) ⟨rfl,trivial,Tarn.Kernel.memOk_nil' _⟩

theorem segmented {a b : Entry} {src w l code arms} (eq : src = a.run)
    (same : b.Same a) (v : Valid b.nodes w) (hs : Checked b.nodes w code l.image arms)
    (size : l.image = 0)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (cd pre) : Runs cd pre code (src cd pre) := by
  subst src
  have run := segmentedWith same v hs h [] [] size.symm cd pre
  rwa [List.append_nil,List.append_nil] at run

/-- With immutable words after the code. The account's own code is what
    the source reads them from. -/
theorem segmentedData {a b : Entry} {src w l code arms n} (eq : src = a.runData n)
    (same : b.Same a) (v : Valid b.nodes w) (hs : Checked b.nodes w code l.image arms)
    (size : l.image = 0)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ data) :
    Runs cd pre (code ++ data) (src cd pre) := by
  subst src
  have run := segmentedWith same v hs h [] data size.symm cd pre
  unfold Entry.runData
  rwa [ownData_eq words own]

/-- With the image that the entry's creations run after the code. -/
theorem segmentedImage {a b : Entry} {src w l code arms image} (eq : src = a.runWith image [])
    (same : b.Same a) (v : Valid b.nodes w) (hs : Checked b.nodes w code l.image arms)
    (size : image.length = l.image)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (cd pre) : Runs cd pre (code ++ image) (src cd pre) := by
  subst src
  have run := segmentedWith same v hs h image [] size cd pre
  rwa [List.append_nil] at run

/-- With both: the image and then the immutable words. -/
theorem segmentedBoth {a b : Entry} {src w l code arms image n} (eq : src = a.runBoth image n)
    (same : b.Same a) (v : Valid b.nodes w) (hs : Checked b.nodes w code l.image arms)
    (size : image.length = l.image)
    (h : checkWith (some arms) b.nodes w l code b.body (cut 0 []) none = true)
    (data : List Nat) (words : data.length = 32*n) (cd pre)
    (own : cd.chain.codeAt (cd.self % 2^160) = code ++ image ++ data) :
    Runs cd pre (code ++ image ++ data) (src cd pre) := by
  subst src
  have run := segmentedWith same v hs h image data size cd pre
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

/-- Define `id : type` as `x`, written out. `run` compiles it too, for the
    files that evaluate it. No proof does, and one too deep for the compiler
    stays without code. Returns whether it has some. -/
private def addLiteral (id : Ident) (type : Name) (x : Expr) (run := false) : CommandElabM Bool := do
  let name := (← getCurrNamespace) ++ id.getId
  let (type,value) := (mkConst type,ShareCommon.shareCommon x)
  let decl := .defnDecl {name, levelParams := [], type, value, hints := .regular 0, safety := .safe}
  liftTermElabM <| addDecl decl
  unless run do return false
  try
    liftTermElabM <| compileDecl decl
    return true
  catch _ => return false

/-- How many steps a flow has. -/
private def Flow.steps : Flow → Nat
  | .method p => p.steps
  | .choose _ a b | .loop _ a b => a.steps + b.steps + 1
  | .branch _ a b p => a.steps + b.steps + p.steps + 1
  | .require _ _ p | .read _ _ p | .write _ _ _ p | .log _ _ p | .arg _ _ p | .recover _ _ p | .ask _ _ _ p | .look _ _ p
  | .create _ _ _ _ p | .code _ _ _ p | .reply _ _ p | .alias _ _ p => p.steps + 1
  | _ => 1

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
private def portions (sizes : List Nat) : List Nat :=
  let rec go : List Nat → Nat → Nat → List Nat
    | [],n,_ => cond (n == 0) [] [n]
    | x::xs,n,sum => if n != 0 && sum + x > portion then n :: go xs 1 x else go xs (n+1) (sum+x)
  go sizes 0 0

/-- The entry that is checked in place of another. -/
structure CheckedEntry where
  name : Ident
  /-- The theorem that it runs as the other does. -/
  same : Ident
  /-- What `name` stands for. A large one is never evaluated by its name. -/
  value : Entry
  /-- Whether `name` has code. -/
  runs : Bool

/-- The entry that is checked in place of `read`, and that it runs as `read`
    does. `fused` is what `fuse` leaves. `tidied` is the simpler one that is
    compared with it, where there is one. -/
def addEntry (read : Ident) : CommandElabM CheckedEntry := do
  let (fused,fuses) := (mkIdent `fused,mkIdent `fuses)
  let source ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo read
  let a ← liftTermElabM do unsafe Term.evalTerm Entry (mkConst ``Entry) read
  let body := a.fuse.body
  let runs ← addLiteral fused ``Entry
    (mkApp2 (mkConst ``Entry.mk) (mkApp (mkConst ``Entry.nodes) (mkConst source)) (toExpr body)) (run := true)
  elabCommand (← `(theorem $fuses : ($fused).Same $read :=
    fused_same (fuse_of_body (p := ($fused).body) (by decide +kernel))))
  let .ok r := Tidying.find a | return ⟨fused,fuses,⟨a.nodes,body⟩,runs⟩
  let (tidied,tidies,tidy) := (mkIdent `tidied,mkIdent `tidies,mkIdent `tidy)
  let runs ← addLiteral tidied ``Entry (toExpr r.entry) (run := true)
  let entry : CheckedEntry := ⟨tidied,tidies,r.entry,runs⟩
  discard <| addLiteral tidy ``Tidy (toExpr r.tidy) (run := true)
  let groups := portions (r.entry.body.split.map Flow.steps)
  if groups.length ≤ 1 then
    elabCommand (← `(theorem $tidies : ($tidied).Same $read :=
      tidy_same $fuses (t := $tidy) (by decide +kernel)))
    return entry
  -- An arm of the table at a time, from the last on.
  let both := mkIdent `tidyMatch
  discard <| addLiteral both ``Match (toExpr (r.tidy.paired a r.entry))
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

/-- How many nodes or facts one declaration checks. -/
private def stretch := 512

/-- `upperCheck`, whole or from stretches. -/
private def addUpper (entry : CheckedEntry) (w : Ident) : CommandElabM Unit := do
  let body := entry.name
  let upperProof := mkIdent `upperCheck
  let witness ← liftTermElabM do unsafe Term.evalTerm Witness (mkConst ``Witness) w
  let t := witness.tries entry.value.nodes
  let facts := witness.facts.length
  let nodes := t.src.size
  if max nodes facts ≤ stretch then
    return ← elabCommand (← `(theorem $upperProof : Valid ($body).nodes $w := upper_ok (by decide +kernel)))
  let tries := mkIdent `tries
  discard <| addLiteral tries ``Tries (toExpr t)
  let whole (kind : Name) (what : Term) (size : Nat) : CommandElabM Term := do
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
  let ofFacts ← whole `facts (← `(Stretch.facts)) facts
  let paired ← whole `pairs (← `(Stretch.pairs $(quote facts))) nodes
  let part (name : Name) (type : Term) : CommandElabM Term := do
    let id := mkIdent name
    elabCommand (← `(theorem $id : $type = true := by decide +kernel))
    return id
  let given ← part `srcGraph (← `(Kernel.graphOk ($body).nodes ($tries).src.nodes ($tries).src.size))
  let middle ← part `midGraph (← `(Kernel.graphOk ($w).mid ($tries).mid.nodes ($tries).mid.size))
  let lower ← part `lowGraph (← `(Kernel.graphOk ($w).low ($tries).low.nodes ($tries).low.size))
  let ids := mkIdent `idsIndex
  elabCommand (← `(kernel_rfl $ids : index ($w).ids = ($tries).ids))
  elabCommand (← `(theorem $upperProof : Valid ($body).nodes $w :=
    valid_of $tries (n := $(quote nodes)) (m := $(quote facts)) (by decide +kernel) $given $middle $lower $ids
      $rewrite $ofFacts $paired))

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

syntax armList := " [" ident,* "]"

/-- `tx_segments entry code witness cuts states [names]` proves `bytecode`, an arm
    of the table at a time. Without the list the names are `armNames`. -/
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
  let eq := mkIdent (`_root_ ++ src ++ `stdCore)
  let upperProof := mkIdent `upperCheck
  addUpper entry w
  elabCommand (← `(example : ($body).body.methods.length = $(quote labels.size) ∧
      ($states).length = $(quote labels.size) := by decide +kernel))
  let mut ids := #[]
  let mut proofs ← `(term| (show Checked ($body).nodes $w $runtime ($l).image [] by simp [Checked]))
  let groups := portions ((flow.methods.map Flow.steps).reverse)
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
      elabCommand (← `(theorem $proof : $check = true := by decide +kernel))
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
  let bytecode := mkIdent `bytecode
  elabCommand (← if entry.runs then `(def $all : List Arm := [$ids,*]) else `(noncomputable def $all : List Arm := [$ids,*]))
  elabCommand (← `(theorem $checked : checkWith (some $all) ($body).nodes $w $l $runtime
      ($body).body (cut 0 []) none = true := by decide +kernel))
  let words ← liftTermElabM <| runWords (src ++ `stdCore)
  let some c ← liftTermElabM <| runImage (src ++ `stdCore) | do
    if let some n := words then
      elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
          (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ data) :
          Runs cd pre ($runtime ++ data) ($source cd pre) :=
        segmentedData (arms := $all) $eq $fuses $upperProof $proofs rfl $checked data size cd pre own))
    else
      elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
          Runs cd pre $runtime ($source cd pre) :=
        segmented (arms := $all) $eq $fuses $upperProof $proofs rfl $checked cd pre))
  let image := mkIdent (`_root_ ++ c)
  let size := mkIdent `imageSize
  elabCommand (← `(theorem $size : ($image).length = ($l).image := by decide +kernel))
  if let some n := words then
    elabCommand (← `(theorem $bytecode (data : List Nat) (size : data.length = 32*$(quote n))
        (cd : TxCall) (pre : Own) (own : cd.chain.codeAt (cd.self % 2^160) = $runtime ++ $image ++ data) :
        Runs cd pre ($runtime ++ $image ++ data) ($source cd pre) :=
      segmentedBoth (arms := $all) $eq $fuses $upperProof $proofs $size $checked data size cd pre own))
  else
    elabCommand (← `(theorem $bytecode (cd : TxCall) (pre : Own) :
        Runs cd pre ($runtime ++ $image) ($source cd pre) :=
      segmentedImage (arms := $all) $eq $fuses $upperProof $proofs $size $checked cd pre))

end Tarn.Tx.DAG
