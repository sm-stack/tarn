/- Declares the entries of a witness that asks for its methods in another order
   or has a region, and proves that each does what the one before it does. `Sharing` says what they are, and the
   kernel checks it by `mirror`. `Segments` has the rest: the simpler entry in
   between, and the blocks of the last one. -/
import Tarn.Tx.Reader
import Tarn.Tx.Sharing
import Tarn.Tx.Asking
import Tarn.Tx.Resume

namespace Tarn.Tx.DAG.Sharing
open Lean Elab
open Command hiding elabCommand
open Resume renaming run → elabCommand

private def trackExpr : Track → Expr
  | .stop => mkConst ``Track.stop
  | .see ps t => mkApp2 (mkConst ``Track.see) (toExpr ps) (trackExpr t)
  | .hold t => mkApp (mkConst ``Track.hold) (trackExpr t)
  | .drop t => mkApp (mkConst ``Track.drop) (trackExpr t)
  | .param x t => mkApp2 (mkConst ``Track.param) (toExpr x) (trackExpr t)
  | .back t => mkApp (mkConst ``Track.back) (trackExpr t)
  | .skip t => mkApp (mkConst ``Track.skip) (trackExpr t)
  | .step t => mkApp (mkConst ``Track.step) (trackExpr t)
  | .fill t => mkApp (mkConst ``Track.fill) (trackExpr t)
  | .fork t u => mkApp2 (mkConst ``Track.fork) (trackExpr t) (trackExpr u)
  | .meet on top tip t u v => mkApp6 (mkConst ``Track.meet) (toExpr on) (toExpr top) (toExpr tip)
      (trackExpr t) (trackExpr u) (trackExpr v)
  | .turns t u => mkApp2 (mkConst ``Track.turns) (trackExpr t) (trackExpr u)

/-- An entry by its name, with a proof that it does what another does. -/
structure Known where
  name : Name
  value : Entry
  same : Option Term := none

/-- Define `name` in this namespace, written out and without code. -/
def literal (name : Name) (type x : Expr) : CommandElabM Unit := do
  unless ← Resume.missing name do return
  let name := (← getCurrNamespace) ++ name
  liftTermElabM <| addDecl <|
    .defnDecl {name, levelParams := [], type, value := ShareCommon.shareCommon x, hints := .regular 0, safety := .safe}
  modifyEnv (addNoncomputable · name)

def prove (name : Name) (type : Term) : CommandElabM Term := do
  elabCommand (← `(theorem $(mkIdent name) : $type = true := by decide +kernel))
  return mkIdent name

/-- An entry with its nodes as a trie, under the names that the reader gives
    those of `read`. -/
private def declare (name : Name) (a : Entry) : CommandElabM Name := do
  let whole := (← getCurrNamespace) ++ name
  literal name (mkConst ``Entry) (toExpr a)
  literal (name ++ `graph) (mkConst ``Graph) (mkApp2 (mkConst ``Graph.mk) (toExpr (index a.nodes)) (mkRawNatLit a.nodes.length))
  Resume.valid (name ++ `valid) (mkApp (mkConst ``Entry.nodes) (mkConst whole))
    (mkConst (whole ++ `graph)) a.nodes.length
  return whole

/-- What `mirror` looks nodes up in, and that they are there. -/
private def lookup (a : Name) : CommandElabM (Term × Term) := do
  let env ← getEnv
  if env.contains (a ++ `graph) && (env.contains (a ++ `valid) || (← Resume.fanout)) then
    return (← `(Graph.bare $(mkCIdent (a ++ `graph))),← `(⟨$(mkCIdent (a ++ `valid)),rfl⟩))
  return (← `(bare ($(mkCIdent a)).nodes),← `(bare_ok _))

private def twinExpr (st : Twin) : Expr :=
  let images (k : Images) := mkAppN (mkConst ``Images.mk) #[toExpr k.to,toExpr k.top,toExpr k.tip]
  let kept := st.kept.foldr (fun k t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Images) (images k) t)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Images))
  mkApp2 (mkConst ``Twin.mk) (images st.toImages) kept

/-- How many steps with one way on a declaration takes, and what is known after
    them: those of `limit` steps of the first flow, or one. -/
private partial def paced (m : Match) (limit : Nat) (t : Track) (st : Twin) (ks : List Flow) (a b : Flow) : Nat × Twin :=
  let rec go (n : Nat) (t : Track) (st : Twin) (ks : List Flow) (p b : Flow) : Nat × Twin :=
    match m.paces t 1 st ks p b with
    | none => (n,st)
    | some st' =>
      let (ks',p',b') := t.lead 1 ks p b
      if n != 0 && limit < a.steps - p'.steps then (n,st) else go (n+1) (t.past 1) st' ks' p' b'
  go 0 t st ks a b

/-- `<b>Same`, that `b` does what `read` does, where `a` does: a declaration
    for each part of about `limit` steps, and `<b>At<i>` for what is known at a
    cut. -/
private partial def compare (read : Name) (a b : Known) (orig : Array (Option Nat)) (base : Option Nat) (limit : Nat) : CommandElabM Known := do
  let .str _ kind := b.name | throwError "no name for an entry"
  let named (what : String) : Name := .mkSimple (kind ++ what)
  let track ← match follow_ a.value b.value orig base with
    | .ok t => pure t
    | .error e => throwError "{b.name} is not {a.name}: {e}"
  literal (named "Track") (mkConst ``Track) (trackExpr track)
  let ((ga,va),(gb,vb)) := (← lookup a.name,← lookup b.name)
  let (match_,first,second) := (mkIdent (named "Match"),mkCIdent a.name,mkCIdent b.name)
  elabCommand (← `(noncomputable def $match_ : Match := ⟨$ga,$gb,.nil,.nil⟩))
  let (count,cuts) := (← IO.mkRef 0,← IO.mkRef 0)
  let m : Match := ⟨bare a.value.nodes,bare b.value.nodes,.nil,.nil⟩
  let next (r : IO.Ref Nat) (what : String) : CommandElabM Name := return named s!"{what}{← r.modifyGet fun i => (i,i+1)}"
  let check (type : Term) : CommandElabM Term := do prove (← next count "Check") type
  -- Where a part leads is computed, so the next one need not go there again.
  let leads (from_ : Term) (st : Twin) : CommandElabM (Term × Term) := do
    let (at_,by_) := (← next cuts "At",← next count "Check")
    literal at_ (mkConst ``Twin) (twinExpr st)
    let (at_,by_) := (mkIdent at_,mkIdent by_)
    elabCommand (← `(kernel_rfl $by_ : $from_ = some $at_))
    return (at_,by_)
  -- What is followed, and the terms for it.
  let rec go (track : Track) (know : Twin) (more : List Flow) (p q : Flow) (t st goal ks a b : Term) : CommandElabM Term := do
    let whole := do check (← `(mirror $match_ $t $st $goal $ks $a $b))
    if p.steps ≤ limit then return ← whole
    let side (yes : Bool) (q : Flow) (more : List Flow) (ks b : Term) := do
      let y : Term := if yes then mkCIdent ``true else mkCIdent ``false
      go (track.side yes) (m.next track know) more (p.onto yes) q (← `(($t).side $y)) (← `(($match_).next $t $st)) goal ks (← `(($a).onto $y)) b
    let apart (yes : Bool) (know : Twin) (p q : Flow) (st goal a b : Term) := do
      let y : Term := if yes then mkCIdent ``true else mkCIdent ``false
      go (track.arm yes) {know with kept := []} [] p q (← `(($t).arm $y)) (← `({($st : Twin) with kept := []})) goal (← `([])) a b
    if m.splits track know p q then
      let first ← check (← `(($match_).splits $t $st $a $b))
      return ← `(mirror_fork $first $(← side true (q.onto true) more ks (← `(($b).onto true)))
        $(← side false (q.onto false) more ks (← `(($b).onto false))))
    if Match.opens track know p q then
      let first ← check (← `(Match.opens $t $st $a $b))
      let (more,ks) := (q.onto true::more,← `(($b).onto true::$ks))
      return ← `(mirror_open $first $(← side true (q.arm true) more ks (← `(($b).arm true)))
        $(← side false (q.arm false) more ks (← `(($b).arm false))))
    let rest (know : Twin) (st : Term) := do
      go track.after know more (p.onto true) (q.onto true) (← `(($t).after)) st goal ks (← `(($a).onto true)) (← `(($b).onto true))
    if Match.joins track know p q then
      let first ← check (← `(Match.joins $t $st $a $b))
      let met ← `(some (.meet ($t).mark))
      return ← `(mirror_meet $first $(← apart true know (p.arm true) (q.arm true) st met (← `(($a).arm true)) (← `(($b).arm true)))
        $(← apart false know (p.arm false) (q.arm false) st met (← `(($a).arm false)) (← `(($b).arm false)))
        $(← rest (track.mark.twin know) (← `((($t).mark).twin $st))))
    if let some inside := m.entered track know p q then
      let (st,first) ← leads (← `(($match_).entered $t $st $a $b)) inside
      return ← `(mirror_turns $first $(← apart true inside p.inside q.inside st (← `(some (($a).aim $b))) (← `(($a).inside)) (← `(($b).inside)))
        $(← rest inside st))
    let (n,know) := paced m limit track know more p q
    if n == 0 then return ← whole
    let (more,p,q) := track.lead n more p q
    let (st',first) ← leads (← `(($match_).paces $t $(quote n) $st $ks $a $b)) know
    -- By a name: the next part has it three times over, and the ones after that nine and more.
    let on := mkIdent (← next cuts "On")
    elabCommand (← `(noncomputable def $on := ($t).lead $(quote n) $ks $a $b))
    `(mirror_past $(quote n) $first
      $(← go (track.past n) know more p q (← `(($t).past $(quote n))) st' goal (← `(($on).1)) (← `(($on).2.1)) (← `(($on).2.2))))
  let proof ← go track {} [] a.value.body b.value.body (mkIdent (named "Track")) (← `({})) (← `(none)) (← `([]))
    (← `(($first).body)) (← `(($second).body))
  let na ← prove (named "From") (← `(named 0 ($first).nodes))
  let nb ← prove (named "Named") (← `(named 0 ($second).nodes))
  let all ← prove (named "All") (← `(($first).nodes.all wordy))
  let words ← prove (named "Words") (← `(($second).nodes.all wordy))
  let alike ← `(mirror_same (a := $first) (b := $second) (m := $match_) $va $vb $na $nb $all $words $proof)
  let whole ← match a.same with
    | none => pure alike
    | some before => `(fun image args => ($alike image args).trans ($before image args))
  let same := mkIdent (named "Same")
  Resume.glue (← `(theorem $same : ($second).Same $(mkCIdent read) := $whole))
  return {b with same := some same}

/-- `asked`, the entry `a` in the order of the build, and that it does what
    `read` does. The arms are checked about `limit` steps at a time. -/
def addAsked (read : Name) (a : Entry) (r : Asking.Arranged) (limit : Nat) : CommandElabM Known := do
  let some arms := r.pairs a | throwError "the order of {read} is not of the same methods"
  unless arms.length == r.moves.length do throwError "the order of {read} has {arms.length} arms and {r.moves.length} places"
  let name ← declare `asked r.entry
  let ((ga,va),(gb,vb)) := (← lookup read,← lookup name)
  let (match_,tables,pairs) := (mkIdent `askedMatch,mkIdent `askedTables,mkIdent `askedArms)
  elabCommand (← `(noncomputable def $match_ : Match := ⟨$ga,$gb,.nil,.nil⟩))
  let o := r.tables
  literal `askedTables (mkConst ``Asking.Tables)
    (mkAppN (mkConst ``Asking.Tables.mk) #[toExpr o.first,toExpr o.methods,toExpr o.key,toExpr o.key',toExpr o.front])
  let (first,second) := (mkCIdent read,mkCIdent name)
  elabCommand (← `(noncomputable def $pairs := ($tables).pairs $match_ ($first).body ($second).body.opened))
  let opens ← prove `askedOpens (← `(($second).body.opens))
  let table ← prove `askedTable (← `(($pairs).any (·.length.ble $(quote arms.length))))
  let mut proof : Term ← `(Asking.alikes_none)
  let mut (lo,sum,now) := (0,0,#[])
  let mut i := 0
  for (p,_) in arms, f in r.moves, k in [1:arms.length+1] do
    (now,sum) := (now.push f,sum+p.steps)
    if sum < limit && k < arms.length then continue
    let moves := .mkSimple s!"askedMoves{i}"
    literal moves (toTypeExpr (List Asking.Moves)) (toExpr now.toList)
    let part ← prove (.mkSimple s!"askedCheck{i}") (← `(Asking.alikes $match_ (($pairs).getD []) $(quote lo) $(mkIdent moves)))
    proof ← `(Asking.alikes_more (n := $(quote k)) $proof $part rfl)
    (lo,sum,now,i) := (k,0,#[],i+1)
  let same := mkIdent `askedSame
  Resume.glue (← `(theorem $same : ($second).Same $first := Asking.asked_same (m := $match_) (o := $tables) $va $vb $opens $table $proof))
  return {name,value := r.entry,same := some same}

/-- What `Segments` simplifies: `a`, which is `read`, or `joined` with the rest
    once. -/
def addJoined (read : Name) (a : Entry) (r : Regions) (limit : Nat) : CommandElabM Known := do
  let a : Known := {name := read, value := a}
  match rejoined a.value #[] r.joins with
  | .error e => throwError "the region of {read}: {e}"
  | .ok none => return a
  | .ok (some d) => compare read a {name := ← declare `joined d.entry, value := d.entry} d.orig none limit

/-- `shared`, the entry with a region, for the simpler one `a` that does what
    `joined` does. -/
def addShared (read : Name) (joined a : Known) (r : Regions) (limit : Nat) : CommandElabM (Known × Split) := do
  let s ← match split a.value #[] r.sites with
    | .error e => throwError "the region of {read}: {e}"
    | .ok s => pure s
  let a ← match joined.same,a.same with
    | some x,some y => pure {a with same := some (← `(fun image args => ($y image args).trans ($x image args)))}
    | _,_ => pure a
  let b := s.placed r.rets r.more
  return (← compare read a {name := ← declare `shared b, value := b} s.orig s.base limit,s)

/-- Keep the source numbering intact. The machine can pass a return
    label or a literal that had no occurrence in the source program. -/
def addFrame (read : Name) (a : Known) (extra : Nodes) (limit : Nat) : CommandElabM Known := do
  let b := {a.value with nodes := a.value.nodes ++ extra}
  let orig := (Array.range a.value.nodes.length).map some ++ Array.replicate extra.length none
  compare read a {name := ← declare `framed b, value := b} orig none limit

end Tarn.Tx.DAG.Sharing
