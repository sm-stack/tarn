/- Declares the entries of a witness that asks for its methods in another order
   or has a region, and proves that each does what the one before it does. `Sharing` says what they are, and the
   kernel checks it by `mirror`. `Segments` has the rest: the simpler entry in
   between, and the blocks of the last one. -/
import Tarn.Tx.Reader
import Tarn.Tx.Sharing
import Tarn.Tx.Asking

namespace Tarn.Tx.DAG.Sharing
open Lean Elab Command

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
private def literal (name : Name) (type x : Expr) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ name
  liftTermElabM <| addDecl <|
    .defnDecl {name, levelParams := [], type, value := ShareCommon.shareCommon x, hints := .regular 0, safety := .safe}
  modifyEnv (addNoncomputable · name)

private def prove (name : Name) (type : Term) : CommandElabM Term := do
  elabCommand (← `(theorem $(mkIdent name) : $type = true := by decide +kernel))
  return mkIdent name

/-- An entry with its nodes as a trie, under the names that the reader gives
    those of `read`. -/
private def declare (name : Name) (a : Entry) : CommandElabM Name := do
  let whole := (← getCurrNamespace) ++ name
  literal name (mkConst ``Entry) (toExpr a)
  literal (name ++ `graph) (mkConst ``Graph) (mkApp2 (mkConst ``Graph.mk) (toExpr (index a.nodes)) (mkRawNatLit a.nodes.length))
  liftTermElabM <| Read.addValid (whole ++ `valid) (mkApp (mkConst ``Entry.nodes) (mkConst whole))
    (mkConst (whole ++ `graph)) a.nodes.length
  return whole

/-- What `mirror` looks nodes up in, and that they are there. -/
private def lookup (a : Name) : CommandElabM (Term × Term) := do
  let env ← getEnv
  if env.contains (a ++ `graph) && env.contains (a ++ `valid) then
    return (← `(Graph.bare $(mkCIdent (a ++ `graph))),← `(⟨$(mkCIdent (a ++ `valid)),rfl⟩))
  return (← `(bare ($(mkCIdent a)).nodes),← `(bare_ok _))

/-- `<b>Same`, that `b` does what `read` does, where `a` does: a declaration
    for each side of a `choose` that has more than `limit` steps. -/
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
  let count ← IO.mkRef 0
  let rec go (p : Flow) (a b t st : Term) : CommandElabM Term := do
    let check (type : Term) : CommandElabM Term := do
      prove (named s!"Check{← count.modifyGet fun i => (i,i+1)}") type
    match p with
    | .choose _ x y =>
      if p.steps ≤ limit then return ← check (← `(mirror $match_ $t $st none [] $a $b))
      let splits ← check (← `(($match_).splits $t $st $a $b))
      let side (p : Flow) (yes : Term) := do
        go p (← `(($a).onto $yes)) (← `(($b).onto $yes)) (← `(($t).side $yes)) (← `(($match_).next $t $st))
      `(mirror_fork $splits $(← side x (← `(true))) $(← side y (← `(false))))
    | _ => check (← `(mirror $match_ $t $st none [] $a $b))
  let proof ← go a.value.body (← `(($first).body)) (← `(($second).body)) (mkIdent (named "Track")) (← `({}))
  let na ← prove (named "From") (← `(named 0 ($first).nodes))
  let nb ← prove (named "Named") (← `(named 0 ($second).nodes))
  let all ← prove (named "All") (← `(($first).nodes.all wordy))
  let words ← prove (named "Words") (← `(($second).nodes.all wordy))
  let alike ← `(mirror_same (a := $first) (b := $second) (m := $match_) $va $vb $na $nb $all $words $proof)
  let whole ← match a.same with
    | none => pure alike
    | some before => `(fun image args => ($alike image args).trans ($before image args))
  let same := mkIdent (named "Same")
  elabCommand (← `(theorem $same : ($second).Same $(mkCIdent read) := $whole))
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
  elabCommand (← `(theorem $same : ($second).Same $first := Asking.asked_same (m := $match_) (o := $tables) $va $vb $opens $table $proof))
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

end Tarn.Tx.DAG.Sharing
