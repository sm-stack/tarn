import Tarn.Tx.Reader.Specialize
import Tarn.Tx.BufferMatch

namespace Tarn.Tx.DAG
open Lean Elab

deriving instance ToExpr for Seen
deriving instance ToExpr for Goal
deriving instance ToExpr for Plan
deriving instance ToExpr for Tidy

/-- A suspended parent and the loop it is carrying. -/
private structure Saved where
  left : Term
  right : Term
  k : Term
  turn : Term
  a : Grow
  b : Grow

/-- Entry shards and local procedure links use the same buffer traversal.
    The caller chooses how to discharge each closed equation. -/
private partial def followBuilt {M : Type → Type} [Monad M] [MonadQuotation M]
    (match_ : Ident) (m : Match) (check : Term → M Term) (known : Seen → M Term)
    (stepEquation : Term → Term → M Term)
    (js p pl st q : Term) (x y : Flow) (plan : Plan) (s : Seen) : M Term := do
  if let some next := BufferMatch.guardStep m plan s x y then
    let z ← known next
    let h ← stepEquation (← `(BufferMatch.guardStep $match_ $pl $st $p $q)) (← `(some $z))
    let rest ← followBuilt match_ m check known stepEquation js (← `(($p).onto true)) (← `(($pl).next)) z
      (← `(($q).onto true)) (x.onto true) (y.onto true) plan.next next
    return ← `(BufferMatch.guardStep_ok $h $rest)
  unless (x matches .built ..) && (y matches .built ..) do
    return ← check (← `(follow $match_ $js $p $pl $st $q))
  let visits (on : Term) (state : Seen) (lo size : Nat) : M (Seen × Term × Term) := do
    let mut proof : Option Term := none
    let mut pos := 0
    let mut s := state
    let mut current := on
    repeat
      let n := min Obligation.bufferVisits (size - pos)
      s := m.visits n (lo+pos) s
      let next ← known s
      let h ← stepEquation (← `(($match_).visits $(quote n) $(quote (lo+pos)) $current)) next
      proof ← match proof with
        | none => pure (some h)
        | some prev => do pure (some (← `(BufferMatch.visits_join (a := $(quote pos)) (b := $(quote n)) $prev $h)))
      current := next
      pos := pos+n
      if pos ≥ size then break
    return (s,current,proof.get!)
  let header ← `(BufferMatch.Pending.handoff $js $pl $p $q)
  let rec pair (fuel : Nat) (left right k turn on : Term) (a b : Grow) (v : Seen)
      (parents : List Saved) : M Term := do
    let leaf := do check (← `(BufferMatch.agree $match_ $k $turn $left $right $on))
    match fuel with
    | 0 => leaf
    | n+1 =>
      if let some (free,next) := BufferMatch.enter m.pairing v a b then
        let z ← known next
        let h ← stepEquation (← `(BufferMatch.enter ($match_).pairing $on $left $right)) (← `(some ($(quote free),$z)))
        let inside := BufferMatch.within m.pairing next true a
        let body ← pair n (← `(($left).inside)) (← `(($right).inside)) k
          (← `(BufferMatch.turn $left $right $(quote free))) (← `(BufferMatch.within ($match_).pairing $z true $left)) a.inside b.inside inside parents
        let rest ← pair n (← `(($left).onto true)) (← `(($right).onto true)) k turn z (a.onto true) (b.onto true) next parents
        return ← `(BufferMatch.loop $h $body $rest)
      if let some next := BufferMatch.fork m.pairing v a b then
        let z ← known next
        let h ← stepEquation (← `(BufferMatch.fork ($match_).pairing $on $left $right)) (← `(some $z))
        let arm (yes : Bool) := do
          let side := quote yes
          let state := BufferMatch.within m.pairing next yes a
          pair n (← `(($left).onto $side)) (← `(($right).onto $side)) k turn
            (← `(BufferMatch.within ($match_).pairing $z $side $left)) (a.onto yes) (b.onto yes) state parents
        let yes ← arm true
        let no ← arm false
        return ← `(BufferMatch.fork_ok $h $yes $no)
      if BufferMatch.childOk a b then
        let h ← check (← `(BufferMatch.childOk $left $right))
        let child ← `(BufferMatch.Pending.more $left $right $turn $k)
        let body ← pair n (← `(($left).child)) (← `(($right).child)) child (← `(none)) on
          a.child b.child v (⟨left,right,k,turn,a,b⟩::parents)
        return ← `(BufferMatch.child $h $body)
      let (count,cursor) := BufferMatch.span m.pairing v a b
      if count != 0 then
        let z ← known cursor
        let h ← stepEquation (← `(BufferMatch.advance ($match_).pairing $(quote count) $on $left $right)) (← `(some $z))
        let rest ← pair n (← `(BufferMatch.past $(quote count) $left)) (← `(BufferMatch.past $(quote count) $right))
          k turn z (BufferMatch.past count a) (BufferMatch.past count b) cursor parents
        return ← `(BufferMatch.advance_ok $h $rest)
      if BufferMatch.ends a b then
        let h ← check (← `(BufferMatch.ends $left $right))
        let tail ← match parents with
          | f::ps => do
            let some next := BufferMatch.resume m.pairing v f.a f.b | check (← `(BufferMatch.Pending.resume $match_ $k $on))
            let z ← known next
            let h ← stepEquation (← `(BufferMatch.resume ($match_).pairing $on $(f.left) $(f.right))) (← `(some $z))
            let rest ← pair n (← `(($(f.left)).afterChild)) (← `(($(f.right)).afterChild)) f.k f.turn z
              f.a.afterChild f.b.afterChild next ps
            `(BufferMatch.resume_ok $h $rest)
          | [] => do
            -- The next buffer starts with the facts established by this
            -- close or hash. Never fold its entire proof into the exit.
            let some next := BufferMatch.exit m.pairing v x y
              | check (← `(BufferMatch.Pending.resume $match_ $k $on))
            let out ← known next
            let end_ ← stepEquation (← `(BufferMatch.exit ($match_).pairing $on $p $q)) (← `(some $out))
            let (next,z,hv) ← visits out next plan.other.lo plan.other.size
            let hf ← followBuilt match_ m check known stepEquation js (← `(($p).onto true)) (← `(($pl).next)) z
              (← `(($q).onto true)) (x.onto true) (y.onto true) plan.next next
            `(BufferMatch.finish (pl := $pl) $end_ $hv $hf)
        return ← `(BufferMatch.done (m := $match_) (k := $k) (st := $on) $h $tail)
      leaf
  let on ← `(($match_).visits ($pl).size ($pl).lo $st)
  let proof ← pair (m.a.nodes+1) (← `(($p).fills)) (← `(($q).fills)) header (← `(none)) on x.fills y.fills
    (m.visits plan.size plan.lo s) []
  `(BufferMatch.handoff (m := $match_) (st := $st) (pl := $pl) (js := $js)
    (a := $p) (b := $q) (by decide +kernel) $proof)

def followBuffer {M : Type → Type} [Monad M] [MonadQuotation M]
    (match_ : Ident) (m : Match) (check : Term → M Term) (known : Seen → M Term)
    (stepEquation : Term → Term → M Term)
    (js p pl st q : Term) (x y : Flow) (plan : Plan) (s : Seen) : M Term := do
  let h ← followBuilt match_ m check known stepEquation js p pl st q x y plan s
  `(follows_of $h)

def WordsInRange (xs : List Nat) := ∀ x ∈ xs, x < W

theorem linkTidied (a b : Entry) (m : Match) (xs : List Nat)
    (fits : m.fits a b = true) (ok : m.BodyFollows xs.length a b) (words : WordsInRange xs)
    (e : Kernel.Env) (cd : TxCall) (s : Own) (r : Run)
    (h : a.program.enter xs e cd s = r) : b.program.enter xs e cd s = r :=
  (tidyBody_eval a b m xs fits ok words e cd s).trans h

end Tarn.Tx.DAG

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-- How many nodes of a graph one declaration looks up in its trie. -/
private def lookups := DAG.Obligation.lookups

/-- What follows the first `n` of the list `xs`, as it is written there. -/
private def behind : Nat → Expr → MetaM Expr
  | 0,xs => return xs
  | n+1,xs => do
    let xs ← if xs.isAppOfArity ``List.cons 3 then pure xs else whnfD xs
    unless xs.isAppOfArity ``List.cons 3 do throwError "expected the nodes of a graph"
    behind n xs.appArg!

/-- Prove `name`: the trie `graph` is of `nodes`, `size` of them. More than
    `lookups` are looked up in several declarations. What one of them leaves
    is a definition, so that the next starts there and not at the first node. -/
def addValid (name : Name) (nodes graph : Expr) (size : Nat) : MetaM Unit := do
  let add (name : Name) (type is : Expr) : MetaM Unit := do
    let value ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq is (mkConst ``Bool.true))
    if let some e ← addWithin (.thmDecl {name, levelParams := [], type, value}) then throw e
  let type := mkApp2 (mkConst ``DAG.Graph.Valid) nodes graph
  let trie := mkApp (mkConst ``DAG.Graph.nodes) graph
  if size ≤ lookups then
    return ← add name type (mkApp3 (mkConst ``Kernel.graphOk) nodes trie (mkApp (mkConst ``DAG.Graph.size) graph))
  let part (i : Nat) := name.appendAfter (toString i)
  let count := (size + lookups - 1) / lookups
  let some hi := (← whnfD (mkApp (mkConst ``DAG.Graph.size) graph)).rawNatLit? | throwError "expected the size of a graph"
  let hi := mkRawNatLit hi
  let list := toTypeExpr (List Kernel.Node)
  let on := mkConst ``Bool.true
  let holds (xs : Expr) (i : Nat) : MetaM Expr := mkAppM ``Trie.holds #[trie,xs,mkRawNatLit (i*lookups)]
  let mut xs := nodes
  let mut steps := #[]
  for i in [0:count-1] do
    let rest := (part i).str "rest"
    addDecl (.defnDecl {name := rest, levelParams := [], type := list, value := ← behind lookups xs,
                        hints := .regular 0, safety := .safe})
    let n := mkRawNatLit lookups
    let after ← mkAppM ``List.drop #[n,xs]
    let next := (part i).str "next"
    if let some e ← addWithin (.thmDecl {name := next, levelParams := [], type := ← mkEq after (mkConst rest),
                                         value := mkApp2 (mkConst ``Eq.refl [1]) list (mkConst rest)}) then throw e
    let is ← holds (← mkAppM ``List.take #[n,xs]) i
    add (part i) (← mkEq is on) is
    let more := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) on
    steps := steps.push (mkAppN (mkConst ``DAG.lists_next) #[trie,xs,mkConst rest,mkRawNatLit (i*lookups),hi,n,
      mkConst next,mkConst (part i),more])
    xs := mkConst rest
  let last := (count-1)*lookups
  let length := mkApp2 (mkConst ``Nat.add) (mkRawNatLit last) (← mkAppM ``List.length #[xs])
  let is ← mkAppM ``Bool.and #[← holds xs (count-1),← mkAppM ``Nat.beq #[length,hi]]
  add (part (count-1)) (← mkEq is on) is
  let all := steps.foldr mkApp (mkAppN (mkConst ``DAG.lists_last) #[trie,xs,mkRawNatLit last,hi,mkConst (part (count-1))])
  let value := mkApp3 (mkConst ``DAG.graph_of) nodes graph all
  if let some e ← addWithin (.thmDecl {name, levelParams := [], type, value}) then throw e

private partial def components (type x : Expr) : MetaM (List Expr) := do
  let t ← whnf type
  unless t.isAppOfArity ``Prod 2 do return [x]
  return (← components (t.getArg! 0) (.proj ``Prod 0 x)) ++ (← components t.appArg! (.proj ``Prod 1 x))

/-- A helper uses the same structural split as an entry. Each leaf
    becomes a closed kernel check before the parent assembles its proof. -/
private def bodyParts (name : Name) (arity : Nat) (a b : DAG.Entry) (m : DAG.Match)
    (t : DAG.Tidy) (limit : Nat) : MetaM Expr := do
  let first := mkConst (name ++ `source)
  let second := mkConst (name ++ `tidied)
  let paired := mkConst (name ++ `tidyMatch)
  let n := mkRawNatLit arity
  let some initial := m.boths (List.range arity) {} | throwError "invalid procedure parameters"
  let index ← IO.mkRef 0
  let prove (test rhs : Expr) : MetaM Expr := do
    let i ← index.modifyGet fun i => (i+1,i+1)
    let key := name ++ Name.mkSimple s!"tidyCheck{i}"
    if let some e ← addWithin (.thmDecl {name := key, type := ← mkEq test rhs,
                                           value := ← mkEqRefl rhs, levelParams := []}) then throw e
    return mkConst key
  let check (test : Expr) := prove test (mkConst ``Bool.true)
  let literal (x : Expr) : MetaM Term := do
    let i ← index.modifyGet fun i => (i+1,i+1)
    let key := name ++ Name.mkSimple s!"tidyAt{i}"
    addDecl (.defnDecl {name := key, type := ← inferType x, value := x, levelParams := [],
                        hints := .regular 0, safety := .safe})
    return mkIdent key
  let expr (x : Term) (ty : Option Expr := none) : MetaM Expr :=
    Term.TermElabM.run' do
      let e ← Term.elabTermEnsuringType x ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  let equation (lhs rhs : Term) : MetaM Term := do
    let l ← expr lhs
    let r ← expr rhs (some (← inferType l))
    return mkIdent (← prove l r).constName!
  let rec go (js : DAG.Goal) (p : DAG.Flow) (plan : DAG.Plan) (st : DAG.Seen) (q : DAG.Flow)
      (split : DAG.Split) : MetaM Expr := do
    let args := #[first,second,paired,toExpr js,toExpr p,toExpr plan,toExpr st,toExpr q]
    let part (theoremName : Name) := mkAppN (mkConst theoremName) args
    match split with
    | .buffer x y pl s =>
      let proof ← DAG.followBuffer (mkIdent paired.constName!) m
        (fun t => do equation t (← `(true))) (fun x => literal (toExpr x)) equation
        (← literal (toExpr js)) (← literal (toExpr p)) (← literal (toExpr plan))
        (← literal (toExpr st)) (← literal (toExpr q)) x y pl s
      expr proof (some (mkApp7 (mkConst ``DAG.Match.Follows) paired first second (toExpr js) (toExpr p) (toExpr st) (toExpr q)))
    | .whole =>
      let test (pl : DAG.Plan) (s : DAG.Seen) := mkApp6 (mkConst ``DAG.follow) paired (toExpr js)
        (toExpr p) (toExpr pl) (toExpr s) (toExpr q)
      if plan.size ≤ DAG.Obligation.visited || !p.visitsFirst then
        return mkApp (part ``DAG.follows_of) (← check (test plan st))
      let mut pos := 0
      let mut cursor := st
      let mut proof := none
      while pos < plan.size do
        let size := min DAG.Obligation.visited (plan.size - pos)
        let next := m.visits size (plan.lo + pos) cursor
        let h ← prove (mkApp4 (mkConst ``DAG.Match.visits) paired (toExpr size)
          (toExpr (plan.lo + pos)) (toExpr cursor)) (toExpr next)
        proof ← match proof with
          | none => pure (some h)
          | some prev => pure (some (mkAppN (mkConst ``DAG.BufferMatch.visits_join)
              #[paired,toExpr st,toExpr next,toExpr plan.lo,toExpr pos,toExpr size,toExpr cursor,prev,h]))
        pos := pos + size
        cursor := next
      return mkAppN (mkConst ``DAG.follows_visited) (args.pop ++ #[toExpr cursor,toExpr q,
        ← mkEqRefl (mkConst ``Bool.true),proof.get!,← check (test plan.remaining cursor)])
    | .cut count on rest =>
      let h ← check (mkAppN (mkConst ``DAG.Match.cuts) #[paired,toExpr count,toExpr p,toExpr plan,toExpr st,toExpr q,toExpr on])
      let tail ← go js (p.drop count.1) (DAG.Plan.drop p count.1 plan) on (q.drop count.2) rest
      return mkApp4 (part ``DAG.follows_cut) (toExpr on) (toExpr count) h tail
    | .fork yes no =>
      let h ← check (mkApp5 (mkConst ``DAG.Match.forks) paired (toExpr st) (toExpr plan) (toExpr p) (toExpr q))
      return mkApp3 (part ``DAG.follows_fork) h
        (← go js (p.onto true) plan.next (m.side true p plan st) (q.onto true) yes)
        (← go js (p.onto false) plan.other (m.side false p plan st) (q.onto false) no)
    | .meet yes no rest =>
      let h ← check (mkApp5 (mkConst ``DAG.Match.parts) paired (toExpr plan) (toExpr st) (toExpr p) (toExpr q))
      let met := m.met plan st
      return mkApp4 (part ``DAG.follows_meet) h
        (← go (.join met) (p.arm true) plan.next (m.side true p plan st) (q.arm true) yes)
        (← go (.join met) (p.arm false) plan.other.next (m.side false p plan st) (q.arm false) no)
        (← go js (p.onto true) plan.other.other met (q.onto true) rest)
    | .turns on turn rest =>
      let h ← check (mkApp6 (mkConst ``DAG.Match.rounds) paired (toExpr plan) (toExpr st) (toExpr on) (toExpr p) (toExpr q))
      return mkApp4 (part ``DAG.follows_turns) (toExpr on) h
        (← go (p.ends q) p.inside plan.next (m.within true on p) q.inside turn)
        (← go js (p.onto true) plan.other (m.within false on p) (q.onto true) rest)
  let params ← check (mkApp3 (mkConst ``DAG.Match.parameters) paired n (toExpr initial))
  let parts ← go (.turn [] []) a.body t.plan initial b.body (m.split limit a.body t.plan initial b.body)
  return mkApp6 (mkConst ``DAG.body_of_parts) paired n first second (toExpr initial) params |> (mkApp · parts)

/-- Both arithmetic and ordered procedures have independent graphs,
    parameter-preserving tidy plans and kernel-checked body equations. -/
def declareBody (name : Name) (arity : Nat) (raw tidied : DAG.Entry) (tidy : DAG.Tidy) : MetaM Unit := do
  let nodes := raw.nodes
  let graph := name ++ `graph
  let localNodes := name ++ `nodes
  let program := name ++ `program
  let first := name ++ `source
  let second := name ++ `tidied
  let plan := name ++ `plan
  let ok := name ++ `tidyCheck0
  let add (n : Name) (value : Expr) : MetaM Unit := do
    addDecl (.defnDecl {name := n, levelParams := [], type := ← inferType value, value,
                        hints := .regular 0, safety := .safe})
    modifyEnv (addNoncomputable · n)
  add localNodes (toExpr nodes)
  add graph (mkApp2 (mkConst ``DAG.Graph.mk) (toExpr (DAG.index nodes)) (mkRawNatLit nodes.length))
  let valid := name ++ `valid
  addValid valid (mkConst localNodes) (mkConst graph) nodes.length
  add first (mkApp2 (mkConst ``DAG.Entry.mk) (mkConst localNodes) (toExpr raw.body))
  add second (toExpr tidied)
  add plan (toExpr tidy)
  add program (mkApp (mkConst ``DAG.Entry.program) (mkConst second))
  -- Both tries are literals. Building them again inside the reduction
  -- of follow would retain every intermediate update for the whole body.
  let target := name ++ `tidiedGraph
  let both := name ++ `tidyMatch
  let m := tidy.paired raw tidied
  add target (mkApp2 (mkConst ``DAG.Graph.mk) (toExpr (DAG.index tidied.nodes)) (mkRawNatLit tidied.nodes.length))
  let ctx (n : Name) := mkApp (mkConst ``DAG.Graph.bare) (mkConst n)
  add both (mkApp4 (mkConst ``DAG.Match.mk) (ctx graph) (ctx target) (toExpr m.to) (toExpr m.bits))
  let check (n : Name) (test : Expr) : MetaM Unit := do
    let on := mkConst ``Bool.true
    if let some e ← addWithin (.thmDecl {name := n, type := ← mkEq test on,
                                          value := ← mkEqRefl on, levelParams := []}) then throw e
  check (name ++ `tidyFits) (mkApp3 (mkConst ``DAG.Match.fits) (mkConst both) (mkConst first) (mkConst second))
  let size := nodes.length
  let steps := raw.body.steps
  let limit := min DAG.Obligation.portion (max 1 (DAG.Obligation.visited * steps / max 1 size))
  let params := #[mkConst both,mkRawNatLit arity,mkConst first,mkConst second]
  let proof ← if size ≤ DAG.Obligation.visited && steps ≤ limit then do
      let test := mkAppN (mkConst ``DAG.Match.bodyCheck) (params.push (mkConst plan))
      check ok test
      pure (mkAppN (mkConst ``DAG.body_of_check) (params ++ #[mkConst plan,mkConst ok]))
    else bodyParts name arity raw tidied m tidy limit
  let type := mkAppN (mkConst ``DAG.Match.BodyFollows) params
  if let some e ← addWithin (.thmDecl {name := name ++ `tidyBody, type, value := proof, levelParams := []}) then throw e

private def finishBody (name : Name) (xs : Array Expr) (runOf : Expr → Expr → Expr) : MetaM Unit := do
  let inputs := natList xs.toList
  let first := name ++ `source
  let second := name ++ `tidied
  let program := name ++ `program
  let ok := name ++ `tidyBody
  let link := name ++ `link1
  withLocalDeclD `bounds (mkApp (mkConst ``DAG.WordsInRange) inputs) fun bounds =>
    withLocalDeclD `e (mkConst ``Kernel.Env) fun e =>
    withLocalDeclD `cd (mkConst ``TxCall) fun cd =>
    withLocalDeclD `s (mkConst ``Own) fun s => do
      let args := xs ++ #[bounds,e,cd,s]
      let run := mkAppN (mkConst ``DAG.Program.enter) #[mkConst program,inputs,e,cd,s]
      let end_ := runOf cd s
      let source := mkAppN (mkConst link) (xs ++ #[e,cd,s])
      let proof := mkAppN (mkConst ``DAG.linkTidied) #[mkConst first,mkConst second,
        mkConst (name ++ `tidyMatch),inputs,mkConst (name ++ `tidyFits),mkConst ok,bounds,e,cd,s,end_,source]
      let type ← mkForallFVars args (← mkEq run end_)
      let value ← mkLambdaFVars args proof
      if let some e ← addWithin (.thmDecl {name := name ++ `link, type, value, levelParams := []}) then throw e

private def returnValues {α : Type} (f : α → List Nat) (x : Tx α) : Tx (List Nat) := do
  let v ← x
  return f v

/-- A procedure returning a tuple can be called in its original type.
    The decoder runs only on success. Failures and effects pass through
    the same bind as in the surface action. -/
private def invoke {α : Type} (program : DAG.Program) (xs : List Nat)
    (decode : List Nat → α) : Tx α := do
  let ys ← (fun cd s => program.enter xs Kernel.noEnv cd s : Tx (List Nat))
  return decode ys

private theorem invoke_eq {α : Type} (program : DAG.Program) (xs : List Nat)
    (encode : α → List Nat) (decode : List Nat → α) (f : Tx α)
    (inverse : ∀ a, decode (encode a) = a)
    (link : ∀ e cd s, program.enter xs e cd s = returnValues encode f cd s) :
    f = invoke program xs decode := by
  have h : (fun cd s => program.enter xs Kernel.noEnv cd s) = returnValues encode f :=
    funext fun cd => funext fun s => link _ cd s
  unfold invoke
  rw [h]
  unfold returnValues
  rw [Tx.bind_assoc]
  simp only [Tx.pure_bind,inverse,Tx.bind_pure]

private theorem invoke_list (program : DAG.Program) (xs : List Nat) (f : Tx (List Nat))
    (link : ∀ e cd s, program.enter xs e cd s = f cd s) :
    f = (fun cd s => program.enter xs Kernel.noEnv cd s) :=
  funext fun cd => funext fun s => (link _ cd s).symm

private def declareCall (name : Name) (xs : Array Expr) (type lhs words : Expr) (list : Bool) : MetaM Unit := do
  let inputs := natList xs.toList
  let entry := mkApp (mkConst ``DAG.Entry.program) (mkConst (name ++ `source))
  let link := mkAppN (mkConst (name ++ `link1)) xs
  let proof ← if list then
      pure (mkApp4 (mkConst ``invoke_list) entry inputs lhs link)
    else do
      let decode ← withLocalDeclD `results (toTypeExpr (List Nat)) fun ys => do
        let items ← (List.range (← stateSize type)).mapM fun i =>
          mkAppM ``List.getD #[ys,mkRawNatLit i,mkRawNatLit 0]
        mkLambdaFVars #[ys] (← stateFrom type items)
      let inverse ← withLocalDeclD `value type fun x => do mkLambdaFVars #[x] (← mkEqRefl x)
      pure (mkAppN (mkConst ``invoke_eq) #[type,entry,inputs,words,decode,lhs,inverse,link])
  let some (_,_,call) := (← inferType proof).eq? | throwError "expected an action equation"
  let value ← mkLambdaFVars xs call
  let n := name ++ `call
  addDecl (.defnDecl {name := n, levelParams := [], type := ← inferType value, value,
                      hints := .regular 0, safety := .safe})
  modifyEnv (addNoncomputable · n)
  let t ← mkForallFVars xs (← mkEq lhs (mkAppN (mkConst n) xs))
  let h ← mkLambdaFVars xs proof
  if let some e ← addWithin (.thmDecl {name := name ++ `call_eq, type := t, value := h, levelParams := []}) then throw e

private def reifyAction (name : Name) (fn : Expr) (arity : Nat) : MetaM DAG.Arms := do
  let fault ← IO.mkRef #[]
  let read : ReadM Expr := do
    let args ← (Array.range arity).mapM fun i => newAtom (mkApp (mkConst ``E.var) (mkRawNatLit i)) false
    readArms fault (fn.beta args)
  let (tree,state) ← read.run {imperative := true, action? := some txHead, path := #[name], depth := arity,
                                procedures := wordBodies.getState (← getEnv)}
  let value ← programArms state tree
  let ap := name ++ `ap
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  addAndCompile (.defnDecl {name := ap, value, type := mkConst ``DAG.Arms, hints, levelParams := [], safety := .safe})
  unsafe evalExpr DAG.Arms (mkConst ``DAG.Arms) (mkConst ap)

private partial def wordState (t : Expr) : Bool :=
  t.isConstOf ``Nat || (t.isAppOfArity ``Prod 2 && wordState (t.getArg! 0) && wordState t.appArg!)

private partial def wordControl (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Bind.bind 6 then
    (e.getArg! 4).isAppOf ``argument && wordControl e.appArg!.getLambdaBody
  else if e.isAppOfArity ``Link.loop 5 then
    wordState (e.getArg! 0) && wordControl (e.getArg! 3).getLambdaBody && wordControl e.appArg!.getLambdaBody
  else if e.isAppOfArity ``_root_.ite 5 then
    wordControl (e.getArg! 3) && wordControl e.appArg!
  else [``Pure.pure,``Link.leave,``throw,``MonadExceptOf.throw,``Link.abort].any e.isAppOf

/-- A helper with a word interface has its own symbolic calldata and
    account. Arrays that the caller owns need an ordered region interface
    and cannot enter the word ABI. -/
private def localAction (name : Name) : MetaM Unit := do
  let env ← getEnv
  if env.contains (name ++ `link1) || env.contains (name ++ `handoff) then return
  let info ← getConstInfo (name ++ `link0)
  let body ← getConstInfo (name ++ `body)
  forallTelescope info.type fun xs eq => do
    let some (t,lhs,_) := eq.eq? | throwError "expected a helper equation"
    unless ← xs.allM (fun x => do return (← whnf (← inferType x)).isConstOf ``Nat) do return
    let list ← isDefEq t (mkConst ``Link.Entry)
    let type := if list then toTypeExpr (List Nat) else t.appArg!
    unless list || (← wordResult type) do return
    let words ← withLocalDeclD `result type fun x => do
      mkLambdaFVars #[x] (natList (← components type x))
    let wrap := if list then mkLambda `x .default t (.bvar 0) else mkApp2 (mkConst ``returnValues) type words
    let app := mkApp wrap (body.value!.beta xs)
    let mut rules : SimpTheorems := {}
    for n in [``Tx.bind_assoc,``Tx.pure_bind,``throw_bind,``Link.split,``Link.abort_bind,``chooseEq,``chooseNe,``chooseLt,``chooseLe] do rules ← rules.addConst n
    let ctx ← Simp.mkContext {} (simpTheorems := #[rules])
    let (r,_) ← Simp.main (← if list then pure app.headBeta else unfoldDefinition app) ctx (methods := Simp.mkDefaultMethodsCore #[])
    -- A local table is allocated and discharged inside the procedure.
    -- Its cells do not occupy slots in the public word interface.
    let tables := (r.expr.find? (·.isAppOf ``Array.replicate)).isSome
    unless wordControl r.expr || tables do return
    -- A caller may establish bounds on table writes that are false
    -- for arbitrary Nat parameters. In that case retain the typed
    -- helper equation and discharge the bounds at the application.
    let some loops ← (if tables then observing? (FromPure.wordLoops r.expr)
      else some <$> FromPure.wordLoops r.expr) | return
    let r ← r.mkEqTrans loops
    let r ← if !tables then pure r else do
      let memory ← FromPure.memory r.expr
      let passes ← FromPure.expandPasses memory.expr
      let cells ← allocateCells passes.expr {maxSteps := 1000000}
      r.mkEqTrans (← memory.mkEqTrans (← passes.mkEqTrans cells))
    let fn ← mkLambdaFVars xs r.expr
    let arms ← reifyAction name fn xs.size
    let (raw,_,sites) ← IO.ofExcept (DAG.lowerProgram arms xs.size)
    let result ← IO.ofExcept (DAG.Tidying.guess raw (arity := xs.size)
      (parameters := sites.filterMap DAG.WordSite.parameter?))
    declareBody name xs.size raw result.entry result.tidy
    let inputs := natList xs.toList
    let first := name ++ `source
    let graph := name ++ `graph
    let valid := name ++ `valid
    let lists : Lists := {nodes := raw.nodes.toArray, part := name ++ `tableProof,
                          loops := ← IO.mkRef (swapped (Flow.lists raw.body) arms.swaps)}
    let h ← withLocalDeclD `e (mkConst ``Kernel.Env) fun e =>
      withLocalDeclD `cd (mkConst ``TxCall) fun cd => do
      withLocalDeclD `hash (← mkArrow (toTypeExpr (List Nat)) (mkConst ``Nat)) fun hash =>
      withLocalDeclD `eq (mkApp2 (mkConst ``DAG.Represents) cd hash) fun eq =>
      withLocalDeclD `s (mkConst ``Own) fun s => do
        let run := mkAppN (mkConst ``DAG.procedureRun) #[mkConst first,mkConst graph,inputs,e,cd,hash,s]
        let h ← linkAction cd hash eq lists s r.expr
        mkLambdaFVars #[e,cd,hash,eq,s] (← mkExpectedTypeHint h (← mkEq (mkApp2 r.expr cd s) run))
    let linked := mkAppN (mkConst ``DAG.linkedAction) #[mkConst first,mkConst graph,mkConst valid,r.expr,inputs,h]
    let equal ← mkEqTrans (← mkCongrArg wrap (mkAppN (mkConst (name ++ `link0)) xs)) (← r.getProof)
    let link := name ++ `link1
    let firstProgram := mkApp (mkConst ``DAG.Entry.program) (mkConst first)
    let (claim,value) ← withLocalDeclD `e (mkConst ``Kernel.Env) fun e =>
      withLocalDeclD `cd (mkConst ``TxCall) fun cd => do
      withLocalDeclD `s (mkConst ``Own) fun s => do
        let end_ := mkApp2 (mkApp wrap lhs) cd s
        let run := mkAppN (mkConst ``DAG.Program.enter) #[firstProgram,inputs,e,cd,s]
        let back ← mkCongrFun (← mkCongrFun (← mkEqSymm equal) cd) s
        let proof := eqTrans run (mkApp2 r.expr cd s) end_ (mkApp3 linked e cd s) back
        let args := xs ++ #[e,cd,s]
        return (← mkForallFVars args (← mkEq run end_),← mkLambdaFVars args proof)
    if let some ex ← addWithin (.thmDecl {name := link, type := claim, value, levelParams := []}) then throw ex
    finishBody name xs (fun cd s => mkApp2 (mkApp wrap lhs) cd s)
    declareCall name xs type lhs words list

/-- Prove each reified word body at symbolic inputs before lowering the
    caller. Its numbered parameters are local to this declaration. -/
private def linkProcedure (proc : DAG.WordProcedure) : MetaM String := do
  let some body := (wordBodies.getState (← getEnv)).toList.find? (·.getPrefix.toString == proc.name)
    | throwError "missing word procedure {proc.name}"
  let name := body.getPrefix
  let link := name ++ `link1
  let info ← getConstInfo (name ++ `link0)
  let nodes := (List.range proc.arity).map Kernel.Node.wvar ++ proc.body.toList
  -- The finish line has its own effect slot, just as in the root graph.
  let nodes := nodes ++ [.wvar nodes.length]
  let raw : DAG.Entry := ⟨nodes,.finish proc.outputs⟩
  let result ← IO.ofExcept (DAG.Tidying.guess raw (arity := proc.arity))
  let .finish ids := result.entry.body | throwError "expected a returning word procedure"
  let ops := match result.entry.nodes.reverse with
    | .wvar i :: rest => if i ≥ proc.arity then rest.reverse else result.entry.nodes
    | _ => result.entry.nodes
  let lines ← IO.ofExcept (ops.mapM exportKernelNode)
  let text := "|".intercalate ("B" :: lines ++ ["N " ++ " ".intercalate (ids.map toString)])
  if (← getEnv).contains link then return text
  declareBody name proc.arity raw result.entry result.tidy
  let graph := name ++ `graph
  let localNodes := name ++ `nodes
  let first := name ++ `source
  let valid := name ++ `valid
  let outputs := toExpr proc.outputs
  forallTelescope info.type fun xs eq => do
    let some (t,lhs,rhs) := eq.eq? | throwError "expected a helper equation"
    let inputs := natList xs.toList
    let words ← withLocalDeclD `output t fun x => do
      mkLambdaFVars #[x] (natList (← components t x))
    let out := words.beta #[rhs]
    let original := words.beta #[lhs]
    let value ← withLocalDeclD `e (mkConst ``Kernel.Env) fun e =>
      withLocalDeclD `cd (mkConst ``TxCall) fun cd =>
      withLocalDeclD `s (mkConst ``Own) fun s => do
        let h ← mkLambdaFVars #[e,cd] (← mkEqRefl out)
        let pr := mkAppN (mkConst ``DAG.linkedWords) #[mkConst graph,mkConst localNodes,inputs,outputs,out,mkConst valid,h,e,cd,s]
        let run := mkAppN (mkConst ``DAG.Program.enter) #[mkApp (mkConst ``DAG.Entry.program) (mkConst first),inputs,e,cd,s]
        let done := mkLambda `x .default t (mkApp2 (mkConst ``Run.returns) (mkApp words (.bvar 0)) s)
        let back ← mkCongrArg done (← mkEqSymm (mkAppN (mkConst (name ++ `link0)) xs))
        let end_ := mkApp2 (mkConst ``Run.returns) original s
        let type ← mkEq run end_
        let proof := mkAppN (mkConst ``Eq.trans [1]) #[mkConst ``Run,run,mkApp2 (mkConst ``Run.returns) out s,end_,pr,back]
        return (← mkForallFVars (xs ++ #[e,cd,s]) type,← mkLambdaFVars (xs ++ #[e,cd,s]) proof)
    if let some e ← addWithin (.thmDecl {name := link, type := value.1, value := value.2, levelParams := []}) then throw e

    finishBody name xs (fun _ s => mkApp2 (mkConst ``Run.returns) original s)

  return text

/-- Define `name` as the entry of the arms `ap`. More than `lookups` nodes are
    definitions of their own, each with the next behind it: Lean's compiler goes
    about six calls deeper for every element of a list that is written out. For
    the body it goes deeper with every part, and less than one call for each. -/
def addRead (name ap : Name) : MetaM Nat := do
  let arms ← unsafe evalExpr DAG.Arms (mkConst ``DAG.Arms) (mkConst ap)
  let (defs,root) := match arms with
    | .program defs root => (defs,root)
    | root => ([],root)
  let procedures ← IO.ofExcept (DAG.wordProcedures defs)
  if !procedures.isEmpty then
    let bodies ← procedures.toList.mapM linkProcedure
    addAndCompile (.defnDecl {name := name ++ `procedureBodies, levelParams := [],
                              type := toTypeExpr (List String), value := toExpr bodies, hints := .regular 0, safety := .safe})
  let entry ← match DAG.lowerBodies procedures root with
    | .ok (entry,_,_) => pure entry
    | .error msg => throwError msg
  let add ← addProposal name entry
  let node := toTypeExpr Kernel.Node
  let nodes := entry.nodes.toArray
  let mut rest := toExpr ([] : List Kernel.Node)
  for i in (List.range ((nodes.size + lookups - 1) / lookups)).reverse do
    rest := (nodes.extract (i*lookups) ((i+1)*lookups)).foldr (fun n xs => mkApp3 (mkConst ``List.cons [0]) node (toExpr n) xs) rest
    if nodes.size > lookups then
      let part := name ++ Name.mkSimple s!"nodes{i}"
      add part (toTypeExpr (List Kernel.Node)) rest
      rest := mkConst part
  add name (mkConst ``DAG.Entry) (mkApp2 (mkConst ``DAG.Entry.mk) rest (toExpr entry.body))
  return nodes.size

/-- The nodes of `read` as a trie, that it holds them, and its lists. -/
private def addGraph (read : Name) : MetaM (Expr × Expr × Lists) := do
  let entry ← entryValue read
  let name := read ++ `graph
  let value := mkApp2 (mkConst ``DAG.Graph.mk) (toExpr (DAG.index entry.nodes)) (mkRawNatLit entry.nodes.length)
  addDecl (.defnDecl {name, levelParams := [], type := mkConst ``DAG.Graph, value := ShareCommon.shareCommon value,
                      hints := .regular 0, safety := .safe})
  let nodes := mkApp (mkConst ``DAG.Entry.nodes) (mkConst read)
  let valid := read ++ `valid
  addValid valid nodes (mkConst name) entry.nodes.length
  let arms ← unsafe evalExpr DAG.Arms (mkConst ``DAG.Arms) (mkConst (read.getPrefix ++ `ap))
  return (mkConst name,mkConst valid,{nodes := entry.nodes.toArray, part := read ++ `tableProof, loops := ← IO.mkRef (swapped (Flow.lists entry.body) arms.swaps)})

private def liftedEntry (value : Expr) : Bool :=
  let used := value.getUsedConstants
  used.contains ``View.toTx && used.contains ``liftM

private def joins (source : Name) (lifted := false) : MetaM Bool := do
  let value := (← getConstInfo source).value!
  -- Lifted entries compare whole turns in independent declarations.
  -- Tracking each write as well would expand the same environments twice.
  if lifted then return (value.find? (·.isConstOf ``Link.joined)).isSome
  -- For typed methods, follow nested loops a step at a time.
  return (value.find? fun e =>
    e.isConstOf ``Link.joined || e.isConstOf ``Link.poke || ((e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5) &&
      ((e.getArg! 3).find? fun t => t.isConstOf ``Link.loop || t.isConstOf ``Link.filled).isSome)).isSome

private def linkCreate (name source : Name) : MetaM Unit := do
  let list := toTypeExpr (List Nat)
  let lhs := mkConst source
  let read := mkConst (name ++ `read)
  Meta.resetCache
  let (graph,ok,lists) ← addGraph (name ++ `read)
  let whole ← joins source
  let proof ← withLocalDeclD `image list fun image => withLocalDeclD `args list fun args =>
    withLocalDeclD `cd (mkConst ``TxCall) fun cd => do
    withLocalDeclD `hash (← mkArrow list (mkConst ``Nat)) fun hash =>
    withLocalDeclD `eq (mkApp2 (mkConst ``DAG.Represents) cd hash) fun eq =>
    withLocalDeclD `pre (mkConst ``Own) fun pre => do
      let data := mkApp3 (mkConst ``Extra.mk) (toExpr ([] : List Nat)) image args
      let run := (← delta? (mkAppN (mkConst ``DAG.sourceRun) #[read,graph,cd,hash,pre,data])).map (·.headBeta)
      let h ← linkAction cd hash eq lists pre (mkApp2 lhs image args)
        (if whole then run.map ({run := ·, part := name ++ `link, whole}) else none)
      mkLambdaFVars #[image,args,cd,hash,eq,pre] h
  let type ← withLocalDeclD `image list fun image => withLocalDeclD `args list fun args => do
    mkForallFVars #[image,args] (← mkEq (mkApp2 (mkConst name) image args)
      (mkApp3 (mkConst ``DAG.Entry.runWith) read image args))
  let value := mkApp5 (mkConst ``DAG.linkedWith) read graph ok lhs proof
  if let some e ← addWithin (.thmDecl {name := name ++ `stdCore, type, value, levelParams := []}) then throw e

/-- How many immutable words the entry has. Every read names it. -/
private def dataWords (e : Expr) : MetaM (Option Expr) := do
  let some t := e.find? (·.isAppOfArity ``immutable 2) | return none
  let n := t.getArg! 0
  if (e.find? fun t => t.isAppOfArity ``immutable 2 && t.getArg! 0 != n).isSome then
    throwError "an entry reads one immutables! block"
  return some n

/-- The definition of the initcode that follows the code, if a creation
    runs one. There is one image, so all of them name the same. -/
private def embedded (e : Expr) : MetaM (Option Name) := do
  let some t := e.find? (·.isAppOfArity ``embed 2) | return none
  let .const c _ := t.getArg! 0 | throwError "embedded initcode is a definition of its own, not {t.getArg! 0}"
  if (e.find? fun t => t.isAppOfArity ``embed 2 && !(t.getArg! 0).isConstOf c).isSome then
    throwError "an entry embeds one initcode"
  return some c

private def linkEntry (name source : Name) (link : Name) (doors : Array Door)
    (bodyOnly := false) : MetaM Unit := do
  let lhs := mkConst source
  let words ← dataWords (← getConstInfo source).value!
  let read := mkConst (name ++ `read)
  let image ← embedded (← getConstInfo source).value!
  let whole ← joins source (doors.isEmpty && liftedEntry (← getConstInfo name).value!)
  let nil := toExpr ([] : List Nat)
  let rhs := match words,image with
    | none, none => mkApp (mkConst ``DAG.Entry.run) read
    | some n, none => mkApp2 (mkConst ``DAG.Entry.runData) read n
    | none, some c => mkApp3 (mkConst ``DAG.Entry.runWith) read (mkConst c) nil
    | some n, some c => mkApp3 (mkConst ``DAG.Entry.runBoth) read (mkConst c) n
  let some (graph,ok,proof) ← actionProof name source link doors words image whole bodyOnly addGraph | return
  let linked := match words,image with
    | none, none => mkAppN (mkConst ``DAG.linked) #[read,graph,ok,lhs,proof]
    | some n, none => mkAppN (mkConst ``DAG.linkedData) #[read,graph,ok,n,lhs,proof]
    | none, some c => mkAppN (mkConst ``DAG.linkedImage) #[read,graph,ok,mkConst c,lhs,proof]
    | some n, some c => mkAppN (mkConst ``DAG.linkedBoth) #[read,graph,ok,mkConst c,n,lhs,proof]
  Meta.resetCache
  let pr ← if name == source then pure linked else mkEqTrans (mkConst (source ++ `same)) linked
  Meta.resetCache
  checkEquation (name ++ `stdCore) (mkConst name) rhs pr

private def finishEntry (name source link : Name) (doors : Array Door) : CommandElabM Unit := do
  let id := mkIdent (`_root_ ++ name)
  let body := mkIdent (`_root_ ++ name ++ `read)
  liftTermElabM <| withCurrHeartbeats <| linkEntry name source link doors
  let eq := mkIdent (`_root_ ++ name ++ `stdCore)
  let runEq := mkIdent (`_root_ ++ name ++ `run_eq)
  let run ← liftTermElabM <| DAG.runOf (name ++ `stdCore) body
  elabCommand (← `(theorem $runEq (cd : TxCall) (pre : Own) :
      $run cd pre = $id cd pre := congrFun (congrFun (Eq.symm $eq) cd) pre))

def specializeTx (name : Name) (decls rulesABI : Array Name) (methods : Array (Name × Syntax) := #[])
    (first : Array Name := #[]) : CommandElabM Unit :=
  specializeWith name decls rulesABI methods first localAction

/-- Read the entry `f` and prove its equation. The link of each method in
    `doors` is a theorem of its own. -/
def readEntry (f : Syntax) (link : Option Name := none) (doors : Array Door := #[]) : CommandElabM Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let .defnInfo info ← getConstInfo name | throwUnsupportedSyntax
  let create := info.type.isArrow && info.type.getNumHeadForalls == 2 &&
    info.type.getForallBody.isAppOf ``Tx && (← liftTermElabM <| forallTelescope info.type fun xs _ =>
      xs.allM fun x => do isDefEq (← inferType x) (toTypeExpr (List Nat)))
  unless create || info.type.isAppOf ``Tx do throwUnsupportedSyntax
  let used := info.value.getUsedConstants
  let wrappers := accessors.getState (← getEnv)
  let normalize : CommandElabM Name := do
    if used.any wrappers.contains || [``View.toTx,``Query.toTx,``liftM,``ForIn.forIn,``Core.tableGet,
        ``Tx.call,``Tx.callcode,``Tx.delegate,``Tx.static,``Tx.create].any used.contains then do
      if liftedEntry info.value then
        elabCommand (← `(section))
        try
          elabCommand (← `(attribute [local implicit_reducible] Tarn.Surface.StdDo.Action))
          specializeTx name #[] #[``FromPure.enterCall,``FromPure.noCall,``FromPure.callBind,``FromPure.callBranch,``FromPure.callRange,
            ``FromPure.digestArray,``FromPure.prefixRange,``FromPure.hashes,``FromPure.slices,``FromPure.readWord,``FromPure.digest_eq,``FromPure.packedNat,``FromPure.wordsNat,``List.map_cons,``List.map_nil,
            ``FromPure.start,``FromPure.seq,``FromPure.req,``FromPure.bind,``FromPure.ret,
            ``FromPure.fail,``FromPure.branch,``FromPure.read,``FromPure.may,``FromPure.nested,``FromPure.loadWord,
            ``FromPure.eq_nat,``FromPure.le_nat,``FromPure.lt_nat,``FromPure.ne_nat,
            ``FromPure.load32,``FromPure.load16,``FromPure.little32,``FromPure.little64,``FromPure.little128,``FromPure.received_eq,``FromPure.byteAt,``FromPure.size,``FromPure.range,``FromPure.argument_eq,``FromPure.packed]
        finally
          elabCommand (← `(end))
      else specializeTx name #[] #[]
      pure (name ++ `specialized)
    else pure name
  let reify (source : Name) : CommandElabM (Option Nat) := do
    liftTermElabM <| withCurrHeartbeats <| checkControl source
    let normalized := mkIdent (`_root_ ++ source)
    let ap := mkIdent (`_root_ ++ name ++ `ap)
    let numbers := doors.map fun d => (quote d.selector : TSyntax `num)
    let methods := doors.map fun d => (⟨d.at_⟩ : Ident)
    elabCommand (← `(set_option maxRecDepth 131072 in def $ap : DAG.Arms := ordered_ap% $normalized [$[$numbers $methods],*]))
    if (← get).messages.hasErrors then return none
    let size ← liftTermElabM <| withCurrHeartbeats <| addRead (name ++ `read) (name ++ `ap)
    if (← get).messages.hasErrors then return none
    if create then
      -- Wrappers are normalized before, by tx_constructor.
      unless source == name do throwError "use tx_constructor for typed constructor arguments"
      if (← liftTermElabM <| embedded (← getConstInfo source).value!).isSome then
        throwError "a constructor cannot embed initcode, its image is the runtime"
      liftTermElabM <| linkCreate name source
      return none
    return some size
  stageEntry name (doors.isEmpty && link.isNone && liftedEntry info.value) normalize reify fun source =>
    finishEntry name source (link.getD (name ++ `link)) doors

private def continuations : Continuations :=
  ⟨fun f => readEntry f, fun n s l ds only => linkEntry n s l ds only, finishEntry⟩

def finishLink := continuations.finishLink

elab "tx_actions " f:ident : command => continuations.checkActions f
elab "tx_turns " f:ident : command => continuations.stageTurns f
elab "tx_link " f:ident : command => withRoom (serial := true) do
  finishLink (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f)
elab "tx_continue " f:ident : command => continuations.resumeEntry f

elab "plain_kernel " f:ident : command => withRoom (readEntry f) (serial := true)

/-- Typed dispatch re-exports the specialized reader through an abbreviation.
    Follow that alias to the declarations owning the procedure numbers. -/
elab "procedure_bodies% " entry:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo entry
  let read := name ++ `read
  let owner := match (← getEnv).find? read with
    | some (.defnInfo d) => d.value.consumeMData.constName?.getD read
    | _ => read
  let bodies := owner ++ `procedureBodies
  if (← getEnv).contains bodies then return mkConst bodies
  return toExpr ([] : List String)

/-- The bytes that have to follow the code of an entry, for the exporter. -/
elab "embedded_image% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let image ← if pending name (← getEnv) then
      embedded (← getConstInfo (name ++ `specialized)).value!
    else DAG.runImage (name ++ `stdCore)
  return match image with
    | some c => mkConst c
    | none => toExpr ([] : List Nat)

end Tarn.Read
