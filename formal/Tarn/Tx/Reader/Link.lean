import Tarn.Tx.Reader.Rules
import Tarn.Tx.Reader.Steps

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-! ### A write or a log

Each ends in the run of its graph, letter for letter, and what follows is
proved for any state. The kernel then compares the two states once. From an
equation for one state it would unfold the graph and look for the state at the
end of each path. -/

section
variable {cd : TxCall} {s s' : Own} {left : Run} {next : Link.Entry} (v : Kernel.Env → Nat → Nat) (ex : Extra)
  (k : DAG.Tail) (e : Kernel.Env) (rule : ∀ r, next cd s' = r → left = if cd.static then .halts else r)
include rule

private theorem wrote (temp x y p) (same : s' = DAG.update temp s (v e x) (v e y))
    (h : ∀ s, next cd s = DAG.Flow.eval v cd ex p k e s) :
    left = DAG.Flow.eval v cd ex (.write temp x y p) k e s := by
  cases same
  exact rule _ (h _)

private theorem emitted (d ts p) (same : s' = s.emit ⟨ts.map (v e),wordsBytes (d.map (v e))⟩)
    (h : ∀ s, next cd s = DAG.Flow.eval v cd ex p k e s) :
    left = DAG.Flow.eval v cd ex (.log d ts p) k e s := by
  cases same
  exact rule _ (h _)

private theorem emitted_bytes (e2 : Kernel.Env) (x y b l ts p)
    (grown : ∀ k : DAG.Tail, b.eval v cd ex k (DAG.fill e []) s = k e2 s)
    (same : s' = s.emit ⟨ts.map (v e2),l.bytes (v e2) ++ DAG.contents e2⟩)
    (h : ∀ s, next cd s = DAG.Flow.eval v cd ex p k (DAG.refill e2 e.arr) s) :
    left = DAG.Flow.eval v cd ex (.built x y b l (.log ts) p) k e s := by
  cases same
  exact (rule _ (h _)).trans (grown fun e2 s => if cd.static then .halts else DAG.Flow.eval v cd ex p k (DAG.refill e2 e.arr)
    (s.emit ⟨ts.map (v e2),l.bytes (v e2) ++ DAG.contents e2⟩)).symm

private theorem emitted_upper (n l ts p) (same : s' = s.emit ⟨ts.map (v e),l.bytes (v e) ++ DAG.contents e⟩)
    (h : ∀ s, next cd s = DAG.Grow.eval v cd ex p k (DAG.refill e (DAG.unders e)) s) :
    left = (DAG.Grow.done n).eval v cd ex (closesUpper v cd ex k l (.log ts) p) e s := by
  cases same
  exact rule _ (h _)

private theorem emitted_closed (n l ts p) (e0 : Kernel.Env) (same : s' = s.emit ⟨ts.map (v e),l.bytes (v e) ++ DAG.contents e⟩)
    (h : ∀ s, next cd s = DAG.Flow.eval v cd ex p k (DAG.refill e e0.arr) s) :
    left = (DAG.Grow.done n).eval v cd ex (closes v cd ex k l (.log ts) p e0) e s := by
  cases same
  exact rule _ (h _)
end

private abbrev Recur := Lists → Expr → Expr → Option Track → MetaM Expr

private def descend (go : Recur) (lists : Lists) (s src : Expr) (run : Option Track := none) :=
  go lists s src run

-- A loop that writes a list. The graph of a turn is not followed, and that of
-- what comes after the loop only where paths meet: in the arm of a join, or
-- if a join comes later.

private def opening (track : Option Track) (rest : Expr) : MetaM (Option (Track × Step)) := do
  let some t := track | return none
  unless t.whole && (!t.joins.isEmpty || (rest.find? (·.isConstOf ``Link.joined)).isSome) do return none
  return (← stepRun t.run (loops := true)).bind fun r => if r.step == ``DAG.Grow.loop then some (t,r) else none

private def afterLoop (opened : Option (Track × Step)) (i? : Option Expr) (ys bs us s : Expr) : MetaM (Option Track) := do
  let some (t,{all, ..}) := opened | return none
  let #[v,cd,ex,k,e,_,_,_,steps,l,o,p] := all | return none
  let e1 ← mkAppM ``DAG.fill #[e,natList []]
  let last := mkAppN (mkConst ``closes) #[v,cd,ex,k,l,o,p,e]
  -- Of two lists the upper one lies on the region of the other.
  let (steps,e1,last) ← if !steps.isAppOfArity ``DAG.Grow.built 7 then pure (steps,e1,last) else do
    let xs := steps.getAppArgs
    let e1 ← mkAppM ``DAG.refill #[e1,mkApp2 (mkConst ``DAG.topped) (natList []) (← mkAppM ``Kernel.Env.arr #[e1])]
    pure (xs[3]!,e1,mkAppN (mkConst ``closesUpper) #[v,cd,ex,last,mkApp (mkConst ``DAG.Front.lead) xs[4]!,xs[5]!,xs[6]!])
  let #[h,_,_,_,steps] := steps.getAppArgs | return none
  let count := i?.getD (mkApp2 v e1 (mkApp (mkConst ``DAG.Head.count) h)).headBeta
  let e2 ← mkAppM ``DAG.refill #[mkApp4 (mkConst ``DAG.Head.env) h e1 count ys,mkApp2 (mkConst ``DAG.topped) bs us]
  return some {t with run := mkAppN (evalOf steps) #[v,cd,ex,steps,last,e2,s]}

-- Unlike a list of words, the buffer itself is the source accumulator.
-- Its cursor is an extra carried word in the graph.
private def packedLoop (go : Recur) (cd : Expr) (lists : Lists) (s : Expr) (type n init turn rest : Expr) (w : Writes) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``Carried #[type])
  let list := toTypeExpr (List Nat)
  let own := mkConst ``Own
  let nat := mkConst ``Nat
  let header ← fixedParts (partOf init 1)
  let start := w.base + (header.map (·.1)).sum
  let state ← mkAppM ``Prod #[type,list]
  let turned ← mkArrow state (← mkArrow own (mkConst ``Run))
  let whole (a b : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) type list a b
  withLocalDeclD `ys list fun ys => withLocalDeclD `bs list fun bs => do withLocalDeclD `us (← mkArrow nat list) fun us => do
    let a := whole (mkApp3 (mkConst ``Carried.make) type inst (mkApp2 (mkConst ``List.tail [0]) nat ys)) bs
    let l : Listed := {ws := bs,bs,us,packed := true,apart := true,ends := some (← firstWord ys,mkRawNatLit w.base)}
    let (B,hb) ← withLocalDeclD `i nat fun i => withLocalDeclD `next turned fun next =>
      withLocalDeclD `k (mkConst ``Link.Grows) fun k => do
        let same ← withLocalDeclD `a type fun a => withLocalDeclD `z nat fun z => withLocalDeclD `xs list fun xs =>
          withLocalDeclD `s own fun s => do
            let zs := mkApp3 (mkConst ``List.cons [0]) nat z (mkApp3 (mkConst ``Carried.words) type inst a)
            mkForallFVars #[a,z,xs,s] (← mkEq (mkApp2 next (whole a xs) s) (mkApp4 k zs xs us s))
        withLocalDeclD `hk same fun hk => withLocalDeclD `s own fun s => do
          let h ← descend go {lists with now := [l]} s (turn.beta #[i,a,next])
          let to := (← inferType h).appArg!
          return (← mkLambdaFVars #[i,ys,bs,us,k,s] to,← mkLambdaFVars #[i,ys,bs,us,next,k,hk,s] h)
    let (R,hr) ← withLocalDeclD `s own fun s => do
      let h ← descend go {lists with now := [{l with apart := false}]} s (rest.beta #[a])
      return (← mkLambdaFVars #[ys,bs,us,s] (← inferType h).appArg!,← mkLambdaFVars #[ys,bs,us,s] h)
    return mkAppN (mkConst ``Link.packedLoop) #[type,inst,cd,s,n,partOf init 0,mkRawNatLit start,partOf init 1,turn,rest,B,R,hb,hr]

private def grownLoop (go : Recur) (cd : Expr) (lists : Lists) (s src : Expr) (track : Option Track) (type n init turn rest : Expr) (breaks : Bool) (w : Writes) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``Carried #[type])
  let list := toTypeExpr (List Nat)
  let own := mkConst ``Own
  let run := mkConst ``Run
  let state ← mkAppM ``Prod #[type,list]
  let leads := mkConst ``Link.Grows
  let lower ← mkArrow (mkConst ``Nat) list
  let turned ← mkArrow state (← mkArrow own run)
  let whole (ys ws : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) type list (mkApp3 (mkConst ``Carried.make) type inst ys) ws
  -- Where the list ends after `i` turns.
  let indexed (i : Expr) := mkApp2 (mkConst ``wadd) (mkApp2 (mkConst ``wshl) (mkRawNatLit 5) i) (mkRawNatLit w.base)
  -- What the end of a turn is given: with a `break` also where that goes.
  let ways {α : Type} (name : Name) (type : Expr) (go : Array Expr → MetaM α) : MetaM α :=
    withLocalDeclD name type fun x => if breaks then withLocalDeclD `out type fun y => go #[x,y] else go #[x]
  let (B,hb) ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `ys list fun ys =>
    withLocalDeclD `ws list fun ws => withLocalDeclD `bs list fun bs => withLocalDeclD `us lower fun us =>
    ways `next turned fun nexts => ways `k leads fun ks => do
      let same ← withLocalDeclD `a type fun a => withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `s own fun s => do
        let one := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) x (natList [])
        let left := mkApp2 nexts[0]! (mkApp4 (mkConst ``Prod.mk [0,0]) type list a (appended ws one)) s
        let right := mkApp4 ks[0]! (mkApp3 (mkConst ``Carried.words) type inst a) (appended bs (mkApp2 (mkConst ``Tarn.bytesOf) (mkNatLit 32) x)) us s
        mkForallFVars #[a,x,s] (← mkEq left right)
      let left (go : Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) := do
        let (some out,some o) := (nexts[1]?,ks[1]?) | go #[]
        let same ← withLocalDeclD `a type fun a => withLocalDeclD `s own fun s => do
          mkForallFVars #[a,s] (← mkEq (mkApp2 out (mkApp4 (mkConst ``Prod.mk [0,0]) type list a ws) s)
            (mkApp4 o (mkApp3 (mkConst ``Carried.words) type inst a) bs us s))
        withLocalDeclD `ho same fun ho => go #[ho]
      withLocalDeclD `hk same fun hk => left fun ho => withLocalDeclD `s own fun s => do
        let now : List Listed := [{ws, bs, us, apart := true, ends := some (indexed i,mkRawNatLit w.base)}]
        let h ← descend go {lists with now} s (turn.beta (#[i,whole ys ws] ++ nexts))
        let to ← without ws h "a turn uses its list other than to add a word"
        if nexts.any ((freeIn to).contains ·.fvarId!) then throwError "a turn uses its list other than to add a word"
        return (← mkLambdaFVars (#[i,ys,bs,us] ++ ks ++ #[s]) to,← mkLambdaFVars (#[i,ys,ws,bs,us] ++ nexts ++ ks ++ #[hk] ++ ho ++ #[s]) h)
  let opened ← opening track rest
  -- After a `break` there are as many words as turns before it.
  let counted (go : Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) :=
    if breaks then withLocalDeclD `i (mkConst ``Nat) fun i => go #[i] else go #[]
  let (R,hr) ← counted fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `ws list fun ws => withLocalDeclD `bs list fun bs => withLocalDeclD `us lower fun us => do
    withLocalDeclD `is (← mkEq bs (mkApp (mkConst ``wordsBytes) ws)) fun is => do
    withLocalDeclD `len (← mkEq (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) ws) (i[0]?.getD n)) fun len =>
    withLocalDeclD `s own fun s => do
      let now : List Listed := [{ws, bs, us, apart := false, ends := some (indexed (i[0]?.getD n),mkRawNatLit w.base)}]
      let h ← descend go {lists with now} s (rest.beta #[whole ys ws]) (← afterLoop opened i[0]? ys bs us s)
      let to ← without ws h "a list that a loop wrote is only hashed, logged, sent or returned"
      return (← mkLambdaFVars (i ++ #[ys,bs,us,s]) to,← mkLambdaFVars (i ++ #[ys,ws,bs,us,is,len,s]) h)
  let h := mkAppN (mkConst (if breaks then ``Link.broken else ``Link.grown)) #[type,inst,cd,s,n,partOf init 0,turn,rest,B,R,hb,hr]
  let some (t,{run := on, same := some same, ..}) := opened | return h
  return eqTrans (mkApp2 src cd s) on t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,on,same])

-- The same where the loop carries the end of the list, a word before its own,
-- or those of two lists.
private def heapedLoop (go : Recur) (cd : Expr) (lists : Lists) (s src : Expr) (track : Option Track) (type n init turn rest : Expr) (breaks : Bool) (w : Writes) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``Carried #[type])
  let nat := mkConst ``Nat
  let list := toTypeExpr (List Nat)
  let lower ← mkArrow nat list
  let own := mkConst ``Own
  let count := if w.upper.isSome then 2 else 1
  let state ← mkAppM ``Prod #[type,listType count]
  let goes := mkConst ``Link.Grows
  let turned ← mkArrow state (← mkArrow own (mkConst ``Run))
  let after_ (ys : Expr) := mkApp2 (mkConst ``List.tail [0]) nat ys
  let whole (ys : Expr) (ws : List Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) type (listType count)
    (mkApp3 (mkConst ``Carried.make) type inst (count.repeat after_ ys)) (bothLists (if w.swap then ws.reverse else ws))
  let swap := toExpr w.swap
  let turn ← if breaks then pure turn else
    withLocalDeclD `i nat fun i => withLocalDeclD `a state fun a => withLocalDeclD `next turned fun next =>
      withLocalDeclD `out turned fun out => mkLambdaFVars #[i,a,next,out] (turn.beta #[i,a,next])
  -- Where the upper list starts, as the graph adds it up.
  let base ← match w.on with
    | none => pure (mkRawNatLit w.base)
    | some room => do
      let some (end_,_) := lists.now.head?.bind (·.ends) | throwError "a list lies on one that ends nowhere"
      pure (offsetBy end_ room)
  let start := match w.upper with
    | none => base
    | some (each,room) =>
      let roof := mkApp2 (mkConst ``wadd) base (mkApp2 (mkConst ``wmul) (mkRawNatLit each) n)
      if room == 0 then roof else mkApp2 (mkConst ``wadd) roof (mkRawNatLit (32*room))
  let opened ← if w.on.isSome then pure none else opening track rest
  let lists_ {α : Type} (go : List Expr → MetaM α) : MetaM α := withLocalDeclD `ws list fun ws =>
    if count == 2 then withLocalDeclD `vs list fun vs => go [ws,vs] else go [ws]
  let bare (ws : List Expr) (h : Expr) (what : String) : MetaM Expr := do
    let mut to ← without ws[0]! h what
    for v in ws.tail do to ← lacks v to what
    return to
  let h ← withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => lists_ fun ws => withLocalDeclD `bs list fun bs =>
      withLocalDeclD `us lower fun us => do
    let bytes (l : Expr) := mkApp (mkConst ``wordsBytes) l
    let suspended := if w.on.isSome then lists.now else []
    let known {α : Type} (go : Array Expr → List Listed → MetaM α) : MetaM α := do
      withLocalDeclD `is (← mkEq bs (bytes ws[0]!)) fun is => do
      if let l::_ := suspended then
        return ← withLocalDeclD `below (← mkEq us l.all) fun below => do
          let more ← suspendedLists suspended us below
          go #[is,below] more
      let some v := ws[1]? | go #[is] []
      withLocalDeclD `is' (← mkEq (mkApp us (mkRawNatLit 0)) (bytes v)) fun is' => go #[is,is'] []
    let leads (next k : Expr) := match ws with
      | [ws,vs] => mkAppN (mkConst ``Link.Both) #[type,inst,swap,ws,vs,bs,us,next,k]
      | _ => mkAppN (mkConst ``Link.Leads) #[type,inst,ws[0]!,bs,us,next,k]
    -- With the upper list closed the region of the other one is on top.
    let first := mkApp us (mkRawNatLit 0)
    let under ← withLocalDeclD `k nat fun k => do mkLambdaFVars #[k] (mkApp us (mkApp2 (mkConst ``Nat.add) k (mkRawNatLit 1)))
    let (end_,end') := (← firstWord ys,← firstWord (after_ ys))
    let top (ws : Expr) (apart : Bool) : Listed := {ws, bs, us, apart, ends := some (end_,start)}
    let low (ws : Expr) (apart : Bool) : Listed := {ws, bs := first, us := under, all := us, apart, ends := some (end',base)}
    let marks := (ws.zip [top,low]).map fun (l,mark) => mark l
    let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
        withLocalDeclD `o goes fun o => known fun is more => withLocalDeclD `hn (leads next k) fun hn =>
        withLocalDeclD `ho (leads out o) fun ho => withLocalDeclD `s own fun s => do
        let now := marks.map (· true) ++ more.map ({· with apart := true})
        let h ← descend go {lists with now} s (turn.beta #[i,whole ys ws,next,out])
        let what := "a turn uses its list other than to add words, start it again and hand it over as bytes"
        let to ← bare ws h what
        if [next,out].any ((freeIn to).contains ·.fvarId!) then throwError what
        return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,
          ← mkLambdaFVars (#[i,ys] ++ ws.toArray ++ #[bs,us,next,out,k,o] ++ is ++ #[hn,ho,s]) h)
    let (R,hr) ← known fun is more => withLocalDeclD `s own fun s => do
      let src := rest.beta #[whole ys ws]
      -- A turn can resume adding to its list after a child closes. Link
      -- against the turn's binders and transport its continuation once.
      -- A table stays indexed so writes use the current frame.
      let parent := suspended.head?.filter fun l => l.bs.isFVar && l.us.isFVar
      let more := if parent.any (·.table.isNone) then suspended else more
      let now := marks.map (fun l => {l false with apart := w.on.isNone && !(l false).used src}) ++ more
      let h ← descend go {lists with now} s src (← afterLoop opened (some i) ys bs us s)
      let to ← bare ws h "a list that a loop wrote is only hashed, logged, sent or returned"
      -- A turn resumed after the inner loop appends to the popped frame.
      -- Name that frame by the loop result, as Grow.run does on return.
      let (to,h) ← do
        let some l := parent | pure (to,h)
        let free := freeIn to
        let true := free.contains l.bs.fvarId! || free.contains l.us.fvarId!
          | pure (to,h)
        let resume ← withLocalDeclD `a lower fun a => do
          let tail ← withLocalDeclD `j nat fun j => mkLambdaFVars #[j] (mkApp a (mkApp (mkConst ``Nat.succ) j))
          mkLambdaFVars #[a] (to.replace fun x =>
            if x == l.all then some a else if x == l.bs then some (mkApp a (mkRawNatLit 0))
            else if x == l.us then some tail else none)
        let back ← mkCongrArg resume (← mkEqSymm is[1]!)
        pure (resume.beta #[us],← mkEqTrans h back)
      return (← mkLambdaFVars #[i,ys,bs,us,s] to,← mkLambdaFVars (#[i,ys] ++ ws.toArray ++ #[bs,us] ++ is ++ #[s]) h)
    let below ← match w.on, lists.now with
      | some _, l::_ => pure l.all
      | _, _ => withLocalDeclD `k nat fun k => mkLambdaFVars #[k] (natList [])
    let own := if count == 2 then #[start,base,swap] else #[base,below]
    return mkAppN (mkConst (if count == 2 then ``Link.doubled else if w.on.isSome then ``Link.heapedOver else ``Link.heaped))
      (#[type,inst,cd,s,n,partOf init 0] ++ own ++ #[turn,rest,B,R,hb,hr])
  let some (t,{run := on, same := some same, ..}) := opened | return h
  return eqTrans (mkApp2 src cd s) on t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,on,same])

-- A loop while a list lies open, in a turn of the one that writes it or after
-- that one. It leaves the list alone or, with `words`, goes on with it.
private def openLoop (go : Recur) (cd : Expr) (lists : Lists) (s src : Expr) (type n init turn rest : Expr) (breaks : Bool) (words : Option Expr) : MetaM Expr := do
  let l::more := lists.now | throwError "expected a list"
  -- A write below this table rebuilds the stack. Abstract the rebuilt
  -- stack before binding a turn and transport all its byte equations.
  -- A scalar captured before the loop keeps the original memory, even
  -- when its expression contains the same table as the current turn.
  unless l.bs.isFVar && l.us.isFVar && (l.table.isNone || words.isSome || lists.abstracted == some src) do
    return ← withLocalDeclD `bs (toTypeExpr (List Nat)) fun bs => do
      withLocalDeclD `us (← inferType l.us) fun us => do
      withLocalDeclD `same (← mkEq bs l.bs) fun same => do
      withLocalDeclD `under (← mkEq us l.us) fun under => do
        let below ← suspendedLists more us under
        let table ← l.table.mapM fun t => do pure {t with is := ← mkEqTrans same t.is}
        let some was ← (match l.indexed with | some h => pure (some h) | none => bytesOf? l.ws)
          | throwError "a list of unknown bytes"
        let indexed ← mkEqTrans same was
        let top := {l with bs, us, table, indexed := some indexed, all := mkApp2 (mkConst ``DAG.topped) bs us}
        let frames := same::under::lists.frames
        let h ← descend go {lists with now := top::below, abstracted := some src, frames} s src
        return mkApp4 (← mkLambdaFVars #[bs,us,same,under] h) l.bs l.us (← mkEqRefl l.bs) (← mkEqRefl l.us)
  let (bs,us) := (l.bs,l.us)
  let nat := mkConst ``Nat
  let list := toTypeExpr (List Nat)
  let own := mkConst ``Own
  let goes := mkConst ``Link.Grows
  let carried := words.getD type
  let inst ← synthInstance (← mkAppM ``Carried #[carried])
  let turned ← mkArrow type (← mkArrow own (mkConst ``Run))
  let turn ← if breaks then pure turn else
    withLocalDeclD `i nat fun i => withLocalDeclD `a type fun a => withLocalDeclD `next turned fun next =>
      withLocalDeclD `out turned fun out => mkLambdaFVars #[i,a,next,out] (turn.beta #[i,a,next])
  let around (x : Listed) := {x with apart := true}
  let what := "a turn uses its loop other than to go on or leave it"
  let checked (nexts : List Expr) (h : Expr) (ws : Option Expr) : MetaM Expr := do
    let to ← match ws with
      | some ws => without ws h "a loop goes on with a list only to add words, start it again and hand it over as bytes"
      | none => return unpaired (← inferType h).appArg!.headBeta
    if nexts.any ((freeIn to).contains ·.fvarId!) then throwError what
    return to
  match words with
  | none =>
    let leads (next k : Expr) := withLocalDeclD `a type fun a => withLocalDeclD `s own fun s => do
      mkForallFVars #[a,s] (← mkEq (mkApp2 next a s) (mkApp4 k (mkApp3 (mkConst ``Carried.words) type inst a) bs us s))
    let make (ys : Expr) := mkApp3 (mkConst ``Carried.make) type inst ys
    withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => do
      let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
        withLocalDeclD `o goes fun o => do
        withLocalDeclD `hn (← leads next k) fun hn => do
        withLocalDeclD `ho (← leads out o) fun ho => withLocalDeclD `s own fun s => do
          let h ← descend go {lists with now := lists.now.map around} s (turn.beta #[i,make ys,next,out])
          let to ← checked [next,out] h none
          return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,← mkLambdaFVars #[i,ys,next,out,k,o,hn,ho,s] h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let h ← descend go lists s (rest.beta #[make ys])
        return (← mkLambdaFVars #[i,ys,bs,us,s] (← checked [] h none),← mkLambdaFVars #[i,ys,s] h)
      return mkAppN (mkConst ``Link.beside) #[type,inst,cd,s,n,init,turn,rest,B,R,bs,us,hb,hr]
  | some words =>
    let (xs,some is) ← added l.ws (partOf init 1)
      | throwError "of two lists that a loop writes, one in its turn adds to the one that is handed over first"
    let some (end_,start) := l.ends | throwError "a loop goes on with a list that ends nowhere"
    let some known ← bytesOf? l.ws | throwError "a list of unknown bytes"
    let here ← mkAppM ``Link.pushed_on #[natList xs,known,is]
    let whole (ys ws : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) words list
      (mkApp3 (mkConst ``Carried.make) words inst (mkApp2 (mkConst ``List.tail [0]) nat ys)) ws
    withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `ws list fun ws => withLocalDeclD `bs list fun bs' => do
      let leads (next k : Expr) := mkAppN (mkConst ``Link.Leads) #[words,inst,ws,bs',us,next,k]
      let ends := some (← firstWord ys,start)
      withLocalDeclD `is (← mkEq bs' (mkApp (mkConst ``wordsBytes) ws)) fun is => do
      let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
        withLocalDeclD `o goes fun o => withLocalDeclD `hn (leads next k) fun hn => withLocalDeclD `ho (leads out o) fun ho =>
        withLocalDeclD `s own fun s => do
          let now := {ws, bs := bs', us, apart := true, ends} :: more.map around
          let h ← descend go {lists with now} s (turn.beta #[i,whole ys ws,next,out])
          let to ← checked [next,out] h ws
          return (← mkLambdaFVars #[i,ys,bs',us,k,o,s] to,← mkLambdaFVars #[i,ys,ws,bs',next,out,k,o,is,hn,ho,s] h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let src := rest.beta #[whole ys ws]
        let l' : Listed := {ws, bs := bs', us, apart := l.apart, ends}
        let now := {l' with apart := l.apart || !l'.used src} :: more
        let h ← descend go {lists with now} s src
        return (← mkLambdaFVars #[i,ys,bs',us,s] (← checked [] h ws),← mkLambdaFVars #[i,ys,ws,bs',is,s] h)
      return mkAppN (mkConst ``Link.continued)
        #[words,inst,cd,s,n,partOf init 0,later end_ xs.length,turn,rest,B,R,us,partOf init 1,(← inferType here).appFn!.appArg!,here,hb,hr]

-- What follows where the array `t.xs` is new. Its size and all of its words
-- go by the names that the rules for lists have.
private def tableWords (cd : Expr) (t : Table) (bs s src : Expr) (go : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let list := toTypeExpr (List Nat)
  -- An instance keeps the state as the loop had it before its lanes went.
  let src ← Core.transform src (pre := fun e => do
    if e.isAppOf ``Link.Lane.get && !e.hasLooseBVars && (freeIn e).contains t.xs.fvarId! then return .visit (← whnf e)
    return .continue)
  let f ← withLocalDeclD `m (mkConst ``Nat) fun m => withLocalDeclD `ws list fun ws => do
    mkLambdaFVars #[m,ws] ((unpaired src).replace fun e =>
      if e.isAppOfArity ``Array.size 2 && e.appArg! == t.xs then some m
      else if e.isAppOfArity ``Link.cells 1 && e.appArg! == t.xs then some ws else none)
  withLocalDeclD `ws list fun ws => do
  withLocalDeclD `is (← mkEq bs (mkApp (mkConst ``wordsBytes) ws)) fun is => do
  withLocalDeclD `len (← mkEq (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) ws) t.size) fun len => do
    let h ← go ws (f.beta #[t.size,ws])
    let to ← without ws h "all of a table is only hashed, logged, sent or returned"
    return mkAppN (mkConst ``Link.tabled) #[cd,s,t.xs,bs,t.size,t.is,t.len,f,to,← mkLambdaFVars #[ws,is,len] h]

private def tabled (go : Recur) (cd : Expr) (lists : Lists) (t : Table) (bs us s src : Expr) (apart := true) (origin := mkRawNatLit 0) (above below : List Listed := []) (tail : Option Expr := none) : MetaM Expr := do
  tableWords cd t bs s src fun ws src => do
    let start := mkApp2 (mkConst ``wadd) (mkApp2 (mkConst ``wshl) (mkRawNatLit 5) t.size) origin
    let current : Listed := {ws, bs, us, apart, ends := some (start,origin), table := some t}
    -- A later child must see the new version even after a write at depth.
    let now := above.foldr (fun r stack =>
      let us := (stack.headD current).all
      {r with us, all := mkApp2 (mkConst ``DAG.topped) r.bs us} :: stack) (current::below)
    -- A nested loop abstracts the entire tail. Preserve its binder
    -- until a write actually changes one of the suspended regions.
    let now := match tail,now with
      | some us,top::more => {top with us, all := mkApp2 (mkConst ``DAG.topped) top.bs us}::more
      | _,_ => now
    descend go {lists with now} s src

-- An array of the words `bs` and of so many elements.
private def array {α : Type} (bs size : Expr) (go : Table → MetaM α) : MetaM α :=
  withLocalDeclD `xs (mkApp (mkConst ``Array [0]) (mkConst ``U256)) fun xs => do
  withLocalDeclD `is (← mkEq bs (mkApp (mkConst ``wordsBytes) (mkApp (mkConst ``Link.cells) xs))) fun is => do
  withLocalDeclD `len (← mkEq (mkApp2 (mkConst ``Array.size [0]) (mkConst ``U256) xs) size) fun len => go ⟨xs,size,is,len⟩

-- A loop that makes a table, or changes the one that is there.
-- Check each table separately so later loops can refer to its result
-- without retaining every reduction needed for its proof.
private def splitTable (lists : Lists) (h : Expr) : MetaM Expr := do
  hoist (← unused lists.part) (← inferType h) h

-- Link two mutable tables in one turn, without flattening their addresses.
private def pairLoop (go : Recur) (cd : Expr) (lists : Lists) (s : Expr) (type n init turn rest : Expr) (breaks : Bool) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``Carried #[type])
  let nat := mkConst ``Nat
  let list := toTypeExpr (List Nat)
  let own := mkConst ``Own
  let goes := mkConst ``Link.Grows
  let state ← inferType init
  let turned ← mkArrow state (← mkArrow own (mkConst ``Run))
  let pair := partOf init 1
  let top::parents := lists.now | throwError noTable
  let some hi := top.table | throwError noTable
  unless hi.xs == partOf pair 1 do throwError "the last carried table must be the top live region"
  let depth := parents.takeWhile fun r => !r.table.any (·.xs == partOf pair 0)
  let lower::_ := parents.drop depth.length | throwError oldTable
  let some lo := lower.table | throwError noTable
  let d := mkRawNatLit depth.length
  let turn ← if breaks then pure turn else
    withLocalDeclD `i nat fun i => withLocalDeclD `a state fun a => withLocalDeclD `next turned fun next =>
      withLocalDeclD `out turned fun out => mkLambdaFVars #[i,a,next,out] (turn.beta #[i,a,next])
  let given ← withLocalDeclD `i nat fun i => withLocalDeclD `ws list fun ws => withLocalDeclD `ts list fun ts => do
    withLocalDeclD `u (← mkArrow nat list) fun u => array (mkApp u d) lo.size fun low => array ts hi.size fun high => do
    withLocalDeclD `under (← mkEq u (mkApp3 (mkConst ``DAG.setRegion) top.us d (mkApp u d))) fun under => do
      let others ← suspendedLists parents u under (some depth.length)
      let suffix ← withLocalDeclD `j nat fun j => do
        let mut k := j
        for _ in [:depth.length+1] do k := mkApp (mkConst ``Nat.succ) k
        mkLambdaFVars #[j] (mkApp u k)
      let args := #[i,ws,low.xs,high.xs,ts,u,under,low.is,low.len,high.is,high.len]
      let v ← mkAppM ``Prod.mk #[mkApp3 (mkConst ``Carried.make) type inst ws,← mkAppM ``Prod.mk #[low.xs,high.xs]]
      let link (s src : Expr) (apart : Bool) : MetaM (Expr × Expr) := do
        let h ← tableWords cd high ts s src fun names src => do
          let head := {top with ws := names,bs := ts,us := u,table := some high,indexed := none,apart := apart || top.apart}
          let above := head :: others.take depth.length
          let below := others.drop (depth.length+1)
          let keep (r : Listed) := {r with apart := apart || r.apart}
          tabled go cd lists low (mkApp u d) suffix s src (apart || lower.apart) ((lower.ends.map (·.2)).getD (mkRawNatLit 0))
            (above.map keep) (below.map keep) (some u)
        let to ← withoutTable high.xs (← withoutTable low.xs (unpaired (← inferType h).appArg!.headBeta))
        return (to,h)
      let ends (next k : Expr) := mkAppN (mkConst ``Link.KeptBoth) #[type,inst,lo.size,hi.size,d,u,next,k]
      let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
        withLocalDeclD `o goes fun o => withLocalDeclD `hn (ends next k) fun hn => withLocalDeclD `ho (ends out o) fun ho =>
        withLocalDeclD `s own fun s => do
          let (to,h) ← link s (turn.beta #[i,v,next,out]) true
          return (← mkLambdaFVars #[i,ws,ts,u,k,o,s] to,← mkLambdaFVars (args ++ #[next,out,k,o,hn,ho,s]) h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let (to,h) ← link s (rest.beta #[v]) false
        return (← mkLambdaFVars #[i,ws,ts,u,s] to,← mkLambdaFVars (args.push s) h)
      return #[B,R,lo.is,lo.len,hi.is,hi.len,hb,hr]
  return ← splitTable lists <| mkAppN (mkConst ``Link.changedBoth)
    (#[type,inst,cd,s,n,partOf init 0,lo.xs,hi.xs,lo.size,hi.size,d,top.bs,top.us,turn,rest] ++ given)

private def tableLoop (go : Recur) (cd : Expr) (lists : Lists) (s : Expr) (run : Option Track) (type n init turn rest : Expr) (breaks : Bool) (there : Option Listed) (origin : Expr) : MetaM Expr := do
  let inst ← synthInstance (← mkAppM ``Carried #[type])
  let nat := mkConst ``Nat
  let list := toTypeExpr (List Nat)
  let own := mkConst ``Own
  let goes := mkConst ``Link.Grows
  let elems := mkApp (mkConst ``Array [0]) (mkConst ``U256)
  let state ← mkAppM ``Prod #[type,elems]
  let turned ← mkArrow state (← mkArrow own (mkConst ``Run))
  if (← opening run rest).isSome then throwError "no rule for a place where paths meet after a loop that has a table. What follows an `if` has to be in both of its sides there: raise `join_after` in Tarn.toml"
  let turn ← if breaks then pure turn else
    withLocalDeclD `i nat fun i => withLocalDeclD `a state fun a => withLocalDeclD `next turned fun next =>
      withLocalDeclD `out turned fun out => mkLambdaFVars #[i,a,next,out] (turn.beta #[i,a,next])
  let whole (ys xs : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) type elems (mkApp3 (mkConst ``Carried.make) type inst ys) xs
  let some _ := there | do
    let below := lists.now.head?.map (·.all) |>.getD (.lam `k nat (natList []) .default)
    let given ← withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `bs list fun bs => do
      withLocalDeclD `us (← mkArrow nat list) fun us => array bs i fun t => do
      withLocalDeclD `same (← mkEq us below) fun same => do
      let parents ← suspendedLists lists.now us same
      let ends (rule : Name) (next k : Expr) := mkAppN (mkConst rule) #[type,inst,i,us,next,k]
      let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
        withLocalDeclD `o goes fun o => withLocalDeclD `hn (ends ``Link.Pushed next k) fun hn =>
        withLocalDeclD `ho (ends ``Link.Kept out o) fun ho => withLocalDeclD `s own fun s => do
          let h ← tabled go cd lists t bs us s (turn.beta #[i,whole ys t.xs,next,out]) true origin [] (parents.map ({· with apart := true}))
          let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
          return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,next,out,k,o,t.is,t.len,same,hn,ho,s] h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let h ← tabled go cd lists t bs us s (rest.beta #[whole ys t.xs]) false origin [] parents
        let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
        return (← mkLambdaFVars #[i,ys,bs,us,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,t.is,t.len,same,s] h)
      return #[B,R,hb,hr]
    return ← splitTable lists <| mkAppN (mkConst ``Link.made_table) (#[type,inst,cd,s,n,partOf init 0,below,turn,rest] ++ given)
  let above := lists.now.takeWhile fun r => !r.table.any (·.xs == partOf init 1)
  let l::below := lists.now.drop above.length | throwError oldTable
  let some old := l.table | throwError noTable
  if let top::upper := above then
    -- The state carries a table below the top. Name every live table by
    -- its projection from this turn's stack, including the read-only ones.
    let d := mkRawNatLit upper.length
    let origin := (l.ends.map (·.2)).getD (mkRawNatLit 0)
    let given ← withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `bs list fun bs => do
      withLocalDeclD `us (← mkArrow nat list) fun us => array (mkApp us d) old.size fun t => do
      withLocalDeclD `same (← mkEq bs top.bs) fun same => do
      withLocalDeclD `under (← mkEq us (mkApp3 (mkConst ``DAG.setRegion) top.us d (mkApp us d))) fun under => do
      let tops ← suspendedLists [top] (mkApp2 (mkConst ``DAG.topped) bs us)
        (← mkCongrArg (← withLocalDeclD `x list fun x => mkLambdaFVars #[x] (mkApp2 (mkConst ``DAG.topped) x us)) same)
      let parents ← suspendedLists (upper ++ l::below) us under (some upper.length)
      let above := tops.map ({· with bs}) ++ parents.take upper.length
      let parent := parents.drop (upper.length+1)
      let lower ← withLocalDeclD `j nat fun j => do
        let mut at_ := j
        for _ in [:upper.length+1] do at_ := mkApp (mkConst ``Nat.succ) at_
        mkLambdaFVars #[j] (mkApp us at_)
      let ends (next k : Expr) := mkAppN (mkConst ``Link.KeptBelow) #[type,inst,old.size,d,bs,us,next,k]
      let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
        withLocalDeclD `o goes fun o => withLocalDeclD `hn (ends next k) fun hn => withLocalDeclD `ho (ends out o) fun ho =>
        withLocalDeclD `s own fun s => do
          let h ← tabled go cd lists t (mkApp us d) lower s (turn.beta #[i,whole ys t.xs,next,out]) true origin
            (above.map ({· with apart := true})) (parent.map ({· with apart := true})) (some us)
          let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
          return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,same,under,t.is,t.len,next,out,k,o,hn,ho,s] h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let h ← tabled go cd lists t (mkApp us d) lower s (rest.beta #[whole ys t.xs]) l.apart origin above parent (some us)
        let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
        return (← mkLambdaFVars #[i,ys,bs,us,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,same,under,t.is,t.len,s] h)
      return #[B,R,old.is,old.len,hb,hr]
    return ← splitTable lists <| mkAppN (mkConst ``Link.changedBelow) (#[type,inst,cd,s,n,partOf init 0,old.xs,old.size,d,top.bs,top.us,turn,rest] ++ given)
  let given ← withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `bs list fun bs => array bs old.size fun t => do
    -- The loop abstracts every suspended table. A read of a parent
    -- must use the corresponding projection of this turn's tail, even
    -- when its bytes came from a write before the loop.
    withLocalDeclD `us (← inferType l.us) fun us => do
    withLocalDeclD `same (← mkEq us l.us) fun same => do
    let parents ← suspendedLists below us same
    let ends (next k : Expr) := mkAppN (mkConst ``Link.Kept) #[type,inst,old.size,us,next,k]
    let (B,hb) ← withLocalDeclD `next turned fun next => withLocalDeclD `out turned fun out => withLocalDeclD `k goes fun k =>
      withLocalDeclD `o goes fun o => withLocalDeclD `hn (ends next k) fun hn => withLocalDeclD `ho (ends out o) fun ho =>
      withLocalDeclD `s own fun s => do
        let h ← tabled go cd lists t bs us s (turn.beta #[i,whole ys t.xs,next,out]) true origin [] parents
        let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
        return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,
          ← mkLambdaFVars #[i,ys,t.xs,bs,us,same,next,out,k,o,t.is,t.len,hn,ho,s] h)
    let (R,hr) ← withLocalDeclD `s own fun s => do
      let h ← tabled go cd lists t bs us s (rest.beta #[whole ys t.xs]) l.apart origin [] parents
      let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
      return (← mkLambdaFVars #[i,ys,bs,us,s] to,
        ← mkLambdaFVars #[i,ys,t.xs,bs,us,same,t.is,t.len,s] h)
    return #[B,R,old.is,old.len,hb,hr]
  return ← splitTable lists <| mkAppN (mkConst ``Link.changed) (#[type,inst,cd,s,n,partOf init 0,old.xs,l.bs,old.size,l.us,turn,rest] ++ given)

private def linkLoop (go : Recur) (cd : Expr) (lists : Lists) (s src e : Expr) (run : Option Track) : MetaM Expr := do
  let #[type,n,init,turn,rest] := e.getAppArgs | throwError "expected a loop"
  let breaks := e.isAppOf ``Link.filled
  if let some words ← tabled? type then
    if pairOfTables type.appArg! then return ← pairLoop go cd lists s words n init turn rest breaks
    unless ← isEmptyTable (partOf init 1) do
      let l::_ := lists.now | throwError noTable
      return ← tableLoop go cd lists s run words n init turn rest breaks (some l) ((l.ends.map (·.2)).getD (mkRawNatLit 0))
    let w::more ← lists.loops.get | throwError "the graph has no loop for this one"
    lists.loops.set more
    let origin ← match w.on with
      | none => pure (mkRawNatLit w.base)
      | some room => do
        let some (end_,_) := lists.now.head?.bind (·.ends) | throwError "a table lies on a list that ends nowhere"
        pure (offsetBy end_ room)
    let h ← tableLoop go cd lists s run words n init turn rest breaks none origin
    let some t := run | return h
    -- Lifted tables use the batched turn comparison in linkEntry.
    unless t.whole do return h
    let h ← hoist (← unused (t.part ++ `table)) (← inferType h) h
    let same ← agreeRun lists.nodes t.part (← inferType h).appArg! t.run
    let h ← mkEqTrans h same
    return ← hoist (← unused (t.part ++ `matches)) (← mkEq (mkApp2 e cd s) t.run) h
  let words ← listed? type
  let mine := words.isSome && (partOf init 1).isAppOf ``List.nil
  if !lists.now.isEmpty then
    if let some t := run then
      if !t.joins.isEmpty || (rest.find? (·.isConstOf ``Link.joined)).isSome then
        throwError "no rule for a second loop between one that writes a list and a place where paths meet. Hand the list over before it"
    unless mine do return ← openLoop go cd lists s src type n init turn rest breaks (words.map (·.1))
  if let some (words,count) := words then
    let w::more ← lists.loops.get | throwError "the graph has no loop for this one"
    lists.loops.set more
    -- Only a single list can have the fixed header of a packed byte buffer.
    if count == 1 && !(partOf init 1).isAppOf ``List.nil then
      let h ← packedLoop go cd lists s words n init turn rest w
      let some t := run | return h
      let h ← hoist (← unused (t.part ++ `packed)) (← inferType h) h
      let same ← agreeRun lists.nodes t.part (← inferType h).appArg! t.run
      return ← hoist (← unused (t.part ++ `matches)) (← mkEq (mkApp2 e cd s) t.run) (← mkEqTrans h same)
    return ← if w.carries then heapedLoop go cd lists s src run words n init turn rest breaks w else grownLoop go cd lists s src run words n init turn rest breaks w
  let inst ← synthInstance (← mkAppM ``Carried #[type])
  let list := toTypeExpr (List Nat)
  -- With a `break` the graph's first word says whether the turn leaves.
  let quits := e.isAppOf ``Link.filled
  let make (ys : Expr) := mkApp3 (mkConst ``Carried.make) type inst
    (if quits then mkApp2 (mkConst ``List.tail [0]) (mkConst ``Nat) ys else ys)
  let own := mkConst ``Own
  let nat := mkConst ``Nat
  let looped ← Track.here run ``DAG.Flow.loop
  let whole := if looped.isSome then run else none
  let run ← mkArrow list (← mkArrow own (mkConst ``Run))
  let (B,hb) ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `ys list fun ys =>
    withLocalDeclD `k run fun k => withLocalDeclD `s own fun s => do
      let to (left : Option Nat) := withLocalDeclD `b type fun b => do
        let words := mkApp3 (mkConst ``Carried.words) type inst b
        let words := left.elim words fun n => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit n) words
        mkLambdaFVars #[b] (mkApp k words)
      let ways ← if quits then pure #[← to (some 0),← to (some 1)] else pure #[← to none]
      let on := looped.map fun (t,all) =>
        let words := mkApp4 (mkConst ``List.map [0,0]) nat nat (mkApp (mkConst ``Kernel.Env.word) (.bvar 0)) (mkApp (mkConst ``DAG.Head.js) all[6]!)
        let next := .lam `e (mkConst ``Kernel.Env) (.app k words) .default
        {t with run := goOn (all.set! 3 next) all[7]! (mkApp4 (mkConst ``DAG.Head.env) all[6]! all[4]! i ys) s}
      let h ← descend go lists s (turn.beta (#[i,make ys] ++ ways)) on
      return (← mkLambdaFVars #[i,ys,k,s] (← inferType h).appArg!,← mkLambdaFVars #[i,ys,k,s] h)
  let (R,hr) ← withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `s own fun s => do
    let at_ := if quits then #[i] else #[]
    let on := looped.map fun (t,all) =>
      let count := if quits then i else (mkApp2 all[0]! all[4]! (mkApp (mkConst ``DAG.Head.count) all[6]!)).headBeta
      {t with run := goOn all all[8]! (mkApp4 (mkConst ``DAG.Head.env) all[6]! all[4]! count ys) s}
    let h ← descend go lists s (rest.beta #[make ys]) on
    return (← mkLambdaFVars (at_ ++ #[ys,s]) (← inferType h).appArg!,← mkLambdaFVars (at_ ++ #[ys,s]) h)
  let h := mkAppN (mkConst (if quits then ``left_early else ``Link.turned)) #[type,inst,cd,s,n,init,turn,rest,B,R,hb,hr]
  let some t := whole | return h
  let some r ← stepRun t.run | return h
  let is := mkAppN (mkConst ``past_loop) r.all
  let some (_,_,to) := (← inferType is).eq? | throwError "expected an equation"
  let is := r.same.elim is fun same => eqTrans t.run r.run to same is
  return eqTrans (mkApp2 e cd s) to t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,to,is])

private def continueAction (go : Recur) (cd : Expr) (current : Lists) (s src : Expr) (run : Option Track) (door : Option Door := none) (lists := current) : MetaM Expr := do
  let some t := run | descend go lists s src
  let t := match door with
    | some m => {t with part := m.link, doors := #[]}
    | none => t
  let located (x : MetaM Expr) : MetaM Expr := match door with
    | some m => do try x catch e => throwErrorAt m.at_ e.toMessageData
    | none => x
  located do
  let h ← descend go lists s src (some t)
  unless t.count % 16 == 0 do return h
  let name ← match door with
    | some m => free m.link
    | none => unused (t.part ++ `part)
  hoist name (← mkEq (mkApp2 src cd s) t.run) h

-- The graph's run asks before each copy of a reply whether there are so many
-- bytes. `to` are the bytes, and `h` the link without that.
private def within (to h : Expr) : MetaM Expr := (copiesIn to).foldrM (fun d h => mkAppM ``Link.within #[d,h]) h

private def linkEffect (go : Recur) (cd hash eq : Expr) (lists : Lists) (s src e : Expr) (run : Option Track) : MetaM Expr := do
  let views := lists.now.filterMap fun l => l.indexed.map fun h => (l.ws,h)
  -- The graph's run is followed to where the source is. Each method and
  -- the rest after a write, a log and every 16 tests and calls are theorems
  -- of their own.
  let at? (t : Option Expr) (n : Nat) : Option Track := do some {← run with run := ← t, count := n}
  let next := (run.map (·.count + 1)).getD 0
  let tested : MetaM (Option (Expr × Expr)) := match run with
    | some t => nextTest t.run
    | none => return none
  -- `h` says that the source is its two ways on, as `tested` gives them. By
  -- `rfl` the kernel would follow every path of the arms to where they end.
  let parted (h : Expr) : MetaM Expr := do
    let some t := run | return h
    unless t.whole do return h
    let some r ← stepRun t.run | return h
    let grows := r.run.isAppOf ``DAG.Grow.eval
    let is ← match r.step with
      | ``DAG.Flow.branch =>
        unless r.all[9]!.isConstOf ``DAG.Flow.pass do return h
        pure (mkAppN (mkConst ``past_branch) (r.all[:9].toArray))
      | ``DAG.Flow.choose => pure (mkAppN (mkConst (if grows then ``past_fork else ``past_choose)) r.all)
      | ``DAG.Flow.require => pure (mkAppN (mkConst (if grows then ``past_need else ``past_require)) r.all)
      | _ => return h
    let some (_,_,ways) := (← inferType is).eq? | throwError "expected an equation"
    let is := r.same.elim is fun same => eqTrans t.run r.run ways same is
    return eqTrans (mkApp2 src cd s) ways t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,ways,is])
  let continueWith (rule : Expr) (door : Option Door := none) (after := lists) : MetaM Expr := do
    let .forallE _ _ (.forallE _ premise concl _) _ ← inferType rule | throwError "expected a rule"
    let lhs := premise.appFn!.appArg!
    let test := concl.appArg!
    let src := lhs.appFn!.appFn!
    let s := lhs.appArg!.headBeta
    let pr ← if test.isAppOfArity ``_root_.ite 5 then
        let runs ← tested
        continueAction go cd lists s src (at? (runs.map fun (no,yes) => if test.appArg!.isBVar then yes else no)
          (if door.isSome then 0 else next)) door
      else descend go after s src run
    let h := mkApp2 rule (← inferType pr).appArg! pr
    if test.isAppOfArity ``_root_.ite 5 then parted h else return h
  let changeWith (rule : Expr) (to : Option Expr := none) : MetaM Expr := do
    let alone : MetaM Expr := do
      let h ← continueWith rule
      match to with
      | some to => within to h
      | none => return h
    let some t := run | alone
    let some {step := c, all, go := goState, ..} ← stepRun t.run | alone
    let xs := all[6:].toArray
    -- The rule, the words before it and after it, what it takes and what follows.
    let some (law,e,e2,given,p) ← (match c with
      | ``DAG.Flow.write => return some (``wrote,all[4]!,all[4]!,xs,xs[3]!)
      | ``DAG.Flow.log => return some (``emitted,all[4]!,all[4]!,xs,xs[2]!)
      | ``DAG.Flow.built => do
        unless xs[4]!.isAppOf ``DAG.Out.log do return none
        if xs[2]!.isAppOf ``DAG.Grow.done && xs.size == 8 && (evalOf xs[5]!).isConstOf ``DAG.Grow.eval then
          return some (``emitted_upper,all[4]!,← mkAppM ``DAG.refill #[all[4]!,mkApp (mkConst ``DAG.unders) all[4]!],
            #[xs[2]!.appArg!,xs[3]!,xs[4]!.appArg!,xs[5]!],xs[5]!)
        if xs[2]!.isAppOf ``DAG.Grow.done && xs.size == 8 then
          return some (``emitted_closed,all[4]!,← mkAppM ``DAG.refill #[all[4]!,← mkAppM ``Kernel.Env.arr #[xs[7]!]],
            #[xs[2]!.appArg!,xs[3]!,xs[4]!.appArg!,xs[5]!,xs[7]!],xs[5]!)
        return some (``emitted_bytes,xs[7]!,← mkAppM ``DAG.refill #[all[4]!,← mkAppM ``Kernel.Env.arr #[xs[7]!]],
          #[all[4]!] ++ xs[:4].toArray ++ #[xs[4]!.appArg!,xs[5]!,xs[8]!],xs[5]!)
      | _ => return none : MetaM (Option (Name × Expr × Expr × Array Expr × Expr))) | alone
    let .forallE _ _ (.forallE _ premise left _) _ ← inferType rule | throwError "expected a rule"
    let after := premise.appFn!.appArg!
    let next := after.appFn!.appFn!
    let h ← withLocalDeclD `s (mkConst ``Own) fun s => do
      mkLambdaFVars #[s] (← continueAction go cd lists s next (some {t with run := goState p all[3]! e2 s, count := 0}))
    return mkAppN (mkConst law) (#[cd,s,after.appArg!,left.appFn!.appArg!,next,all[0]!,all[2]!,all[3]!,e,rule] ++ given ++
      #[← mkEqRefl after.appArg!,h])
  if e.isAppOfArity ``_root_.ite 5 then
    let p := (e.getArg! 1).consumeMData
    let b := e.appArg!.consumeMData
    let reverts := (b.isAppOf ``throw || b.isAppOf ``MonadExceptOf.throw) && (thrown? b).isNone
    unless p.isAppOf ``Eq && (isFlag? p).isNone do
      let (t,is) ← match isFlag? p with
        | some b => do
          let (q,i,h) ← flagOf b
          let t ← testOf q
          pure (t,← testProof p t (mkApp4 (mkConst ``Link.flag_is) b q i h))
        | none => do
          let t ← testOf p
          pure (t,← testProof p t (mkApp (mkConst ``Iff.refl) p))
      let runs ← tested
      let (on,off) := if reverts then (lists,lists) else lists.arms (e.getArg! 3) b
      let yes ← continueAction go cd lists s (e.getArg! 3) (at? (runs.map (·.2)) next) none on
      let no ← if reverts then mkEqRefl (mkApp2 b cd s) else continueAction go cd lists s b (at? (runs.map (·.1)) next) none off
      return ← parted <| mkAppN (mkConst ``Link.split_on) #[cd,s,t,p,e.getArg! 2,is,e.getArg! 3,b,
        (← inferType yes).appArg!,(← inferType no).appArg!,yes,no]
    let args := #[cd, s, p.appFn!.appArg!, p.appArg!, e.getArg! 3]
    let door := run.bind (·.door? p)
    if reverts then return ← continueWith (mkAppN (mkConst ``Link.elseFail) args) door
    let runs ← tested
    let (on,off) := lists.arms (e.getArg! 3) b
    let yes ← continueAction go cd lists s (e.getArg! 3) (at? (runs.map (·.2)) 0) door on
    let no ← descend go off s b (at? (runs.map (·.1)) 0)
    return ← parted <| mkAppN (mkConst ``Link.branch)
      (args ++ #[b, (← inferType yes).appArg!, (← inferType no).appArg!, yes, no])
  if e.isAppOf ``Pure.pure then return ← mkEqRefl (mkApp2 e cd s)
  unless e.isAppOfArity ``Bind.bind 6 do throwError "unsupported ordered link {e}"
  let a ← primitive (e.getArg! 4).consumeMData
  let k := e.appArg!.consumeMData
  if a.isAppOfArity ``Link.copied 2 then
    let runs ← tested
    let (off,len) := (a.getArg! 0,a.appArg!)
    let (to,h) ← withLocalDeclD `small (← mkAppM ``LT.lt #[len,← mkAppM ``HPow.hPow #[mkNatLit 2,mkNatLit 64]]) fun small => do
      let bs := mkApp3 (mkConst ``bytesAt) (mkApp (mkConst ``Call.data) (mkApp (mkConst ``TxCall.toCall) cd)) off len
      let h ← continueAction go cd lists s (k.beta #[bs]) (at? (runs.map (·.2)) next)
      return ((← inferType h).appArg!,← mkLambdaFVars #[small] h)
    return mkAppN (mkConst ``Link.copies) #[cd,s,off,len,k,to,h]
  if a.isAppOfArity ``Core.hashData 4 then
    return ← continueWith (mkAppN (mkConst ``Link.hashedData) #[cd,s,a.getArg! 2,a.appArg!,k])
  if let some bs := hashed? a then
    if lists.now.any (fun l => l.packed && l.ws == unpaired bs) then
      return ← continueWith (mkAppN (mkConst ``Link.hashes) #[cd,s,bs,bs,← mkEqRefl bs,k]) (after := {lists with now := lists.now.tail})
    let (to,is) ← bytesProof views cd bs
    if let some (sel,xs,ps,cuts) ← fixedBytes? bs then
      let ws := natList (cuts.map (·.1))
      let cs := toExpr (cuts.map (·.2))
      let same ← mkEqRefl (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[ws,cs]])
      return ← continueWith (match sel with
        | none => mkAppN (mkConst ``Link.hashes_fixed) #[cd,s,bs,natList xs,partList ps,is,ws,cs,same,k]
        | some sel => mkAppN (mkConst ``Link.hashes_typed) #[cd,s,bs,sel,natList xs,partList ps,is,ws,cs,same,k])
    let h ← continueWith (mkAppN (mkConst ``Link.hashes) #[cd,s,bs,to,is,k])
    -- A run that is followed is past the hash already.
    if (copiesIn to).isEmpty then return h
    if let some t := run then if (← stepRun t.run).isSome then return h
    return ← within to h
  if a.isAppOfArity ``Tx.logBytes 2 then
    let (to,is) ← bytesProof views cd a.appArg!
    return ← changeWith (mkAppN (mkConst ``Link.logs) #[cd,s,a.getArg! 0,a.appArg!,to,is,k]) (some to)
  if a.isAppOfArity ``Link.peek 2 || a.isAppOfArity ``Link.poke 3 then
    let above := lists.now.takeWhile fun r => !r.table.any (·.xs == a.getArg! 0)
    let {bs, us, apart, ends, table := some t, ..}::below := lists.now.drop above.length
      | throwError (if lists.now.any (·.table.isSome) then oldTable else noTable)
    if a.isAppOf ``Link.peek then
      return ← continueWith (mkAppN (mkConst ``Link.peeked) #[cd,s,t.xs,bs,t.is,a.appArg!,k])
    let given ← withLocalDeclD `bs (toTypeExpr (List Nat)) fun bs => array bs t.size fun t => withLocalDeclD `s (mkConst ``Own) fun s => do
      let h ← tabled go cd lists t bs us s (k.beta #[t.xs]) apart ((ends.map (·.2)).getD (mkRawNatLit 0)) above below
      let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
      return #[← mkLambdaFVars #[bs,s] to,← mkLambdaFVars #[t.xs,bs,t.is,t.len,s] h]
    return mkAppN (mkConst ``Link.poked) (#[cd,s,t.xs,bs,t.size,t.is,t.len,a.getArg! 1,a.appArg!,k] ++ given)
  if a.isConstOf ``caller then return ← continueWith (mkApp3 (mkConst ``Link.sender) cd s k)
  if a.isAppOf ``Core.req then
    let b := a.appFn!.appArg!.consumeMData
    let (p,i,same) ← flagOf b
    let p := p.consumeMData
    -- A lone comparison has a rule of its own.
    unless b.isAppOf ``Decidable.decide && [``Eq,``LT.lt,``LE.le].any p.isAppOf do
      let t ← testOf p
      return ← continueWith (mkAppN (mkConst ``Link.required)
        #[cd,s,t,p,i,b,same,← testProof p t (mkApp (mkConst ``Iff.refl) p),k])
    let x := p.appFn!.appArg!
    let y := p.appArg!
    if p.isAppOf ``Eq && (← isZero y) then
      return ← continueWith (mkApp4 (mkConst ``Link.zero) cd s x k)
    let r := if p.isAppOf ``LE.le then ``Link.le else if p.isAppOf ``LT.lt then ``Link.lt else ``Link.eq
    return ← continueWith (mkApp5 (mkConst r) cd s x y k)
  if let some (lifted,sum,x,y) := sum? a then
    let r := match lifted,sum with
      | false,true => ``Link.add
      | false,false => ``Link.sub
      | true,true => ``Link.add_lifted
      | true,false => ``Link.sub_lifted
    return ← continueWith (mkApp5 (mkConst r) cd s x y k)
  if !lists.now.isEmpty && (a.isAppOf ``logWords || a.isAppOf ``logWord) then
    let (ts,d) := (a.appFn!.appArg!,a.appArg!)
    if a.isAppOf ``logWord then return ← changeWith (mkApp5 (mkConst ``Link.logged_over) cd s ts d k)
    let bs := mkApp (mkConst ``wordsBytes) d
    let (to,is) ← bytesProof views cd bs
    return ← changeWith (mkAppN (mkConst ``Link.logs) #[cd,s,ts,bs,to,is,k])
  if a.isAppOf ``logWords then
    return ← changeWith (mkApp5 (mkConst ``Link.loggedWords) cd s a.appFn!.appArg! a.appArg! k)
  if a.isAppOf ``mappingSlot || a.isAppOf ``logWord then
    let rule := if a.isAppOf ``mappingSlot then ``Link.mapping else ``Link.logged
    let args := if rule == ``Link.mapping then #[cd,hash,eq] else #[cd]
    return ← (if rule == ``Link.mapping then (continueWith ·) else changeWith) (mkAppN (mkConst rule) (args ++ #[s,a.appFn!.appArg!,a.appArg!,k]))
  if a.isAppOfArity ``Link.probe 3 || a.isAppOfArity ``Tx.recover 4 || a.isAppOfArity ``Tx.precompile 2 || a.isAppOfArity ``Tx.precompileSlice 3 || fullReply a then
    let here ← Track.here run ``DAG.Flow.closed
    let (R,hk) ← withLocalDeclD `d (toTypeExpr (List Nat)) fun d => withLocalDeclD `a (mkConst ``Nat) fun x => do
      let on := here.map fun (t,all) =>
        {t with run := goOn all all[9]! (mkApp3 (mkConst ``DAG.bindWord) all[4]! all[8]! x) s d}
      let arg := if a.isAppOf ``Link.probe then mkApp2 (mkConst ``Link.AnswerWords.mk) x (mkApp (mkConst ``DAG.lane) d)
        else if fullReply a then d else x
      let h ← if a.isAppOf ``Link.probe then continueAction go cd lists s (k.beta #[arg]) (on.map ({· with count := 0}))
        else descend go lists s (k.beta #[arg]) on
      return (← mkLambdaFVars #[d,x] (← inferType h).appArg!,← mkLambdaFVars #[d,x] h)
    let law := if a.isAppOf ``Link.probe then ``Link.probed else if a.isAppOf ``Tx.recover then ``Link.recovered
      else if a.isAppOf ``Tx.precompileSliceReply then ``Link.fullSlice
      else if a.isAppOf ``Tx.precompileReply then ``Link.fullCall
      else if a.isAppOf ``Tx.precompileSlice then ``Link.slicedCall
      else ``Link.precompiled
    return mkAppN (mkConst law) (#[cd,s] ++ a.getAppArgs ++ #[k,R,hk])
  let under (x : Name) (type : Expr) (on : Expr → Option Track) : MetaM (Expr × Expr) := withLocalDeclD x type fun x => do
    let h ← descend go lists s (k.beta #[x]) (on x)
    return (← mkLambdaFVars #[x] (← inferType h).appArg!,← mkLambdaFVars #[x] h)
  for (name,look) in [(``Tx.gas,``DAG.Look.gas),(``Tx.balance,``DAG.Look.balance),
      (``Tx.codeSize,``DAG.Look.codeSize),(``Tx.codeHash,``DAG.Look.codeHash)] do
    if a.getAppFn.isConstOf name then
      let here ← Track.here run ``DAG.Flow.look
      let (R,hk) ← under `n (mkConst ``Nat) fun n => here.map fun (t,all) =>
        {t with run := goOn all all[8]! (mkApp3 (mkConst ``DAG.bindWord) all[4]! all[7]! n) s}
      return mkAppN (mkConst ``Link.looked) #[cd,s,mkAppN (mkConst look) a.getAppArgs,k,R,hk]
  if a.isAppOfArity ``Tx.codeWords 3 then
    let here ← Track.here run ``DAG.Flow.code
    let n := (← getNatValue? (a.getArg! 2)).getD 0
    let (R,hk) ← under `f (← mkArrow (mkConst ``Nat) (mkConst ``U256)) fun f => here.map fun (t,all) =>
      let word (i : Nat) := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) (.app f (mkRawNatLit i))
      let words := (List.range n).foldr (fun i ws => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (word i) ws)
        (.app (mkConst ``List.nil [0]) (mkConst ``Nat))
      {t with run := goOn all all[9]! (mkApp3 (mkConst ``DAG.assign) all[4]! all[8]! words) s}
    return mkAppN (mkConst ``Link.coded) (#[cd,s] ++ a.getAppArgs ++ #[k,R,hk])
  if a.isAppOfArity ``Tx.replyWord 2 then
    return ← continueWith (mkApp5 (mkConst ``Link.replied) cd s (a.getArg! 0) a.appArg! k)
  if a.isAppOf ``mappingKey then
    return ← continueWith (mkApp6 (mkConst ``Link.key) cd hash eq s a.appArg! k)
  if a.isAppOf ``sstore || a.isAppOf ``tstore then
    let w ← withCanUnfoldPred (fun _ c => pure (c.name != ``Tx.write)) (whnf a)
    unless w.isAppOf ``Tx.write do throwError "expected a state update, got {w}"
    return ← changeWith (mkApp4 (mkConst ``Link.write) cd s w.appArg! k)
  let read ← withTransparency .all <| whnf (mkApp2 a cd s)
  unless read.isAppOf ``RunWith.pure do throwError "expected a read, got {read}"
  let next := k.beta #[read.appFn!.appArg!]
  let named := a.isAppOfArity ``Link.named 1 || a.isAppOfArity ``Link.parameter 2
  let h ← descend go lists s (if named then next.replace value? else next) run
  return mkAppN (mkConst ``Link.passed) #[e.getArg! 2,cd,s,a,read.appFn!.appArg!,k,← mkEqRefl read,(← inferType h).appArg!,h]

/-- Link one bind at a time. The rule's premise supplies the exact next
    expression and state. Pure reads reduce at the head only. -/
partial def linkAction (cd hash eq : Expr) (lists : Lists) (s src : Expr) (run : Option Track := none) : MetaM Expr := do
  if let some t := run then
    if let some {run := on, same := some same, ..} ← stepRun t.run true then
      let h ← linkAction cd hash eq lists s src (some {t with run := on})
      return eqTrans (mkApp2 src cd s) on t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,on,same])
  let e := src.headBeta.consumeMData
  let lists := lists.before e
  let go : Recur := fun ls st x t => linkAction cd hash eq ls st x t
  let views := lists.now.filterMap fun l => l.indexed.map fun h => (l.ws,h)
  if let .letE _ _ v body _ := e then return ← linkAction cd hash eq lists s (body.instantiate1 v) run
  if let some t := run then
    if let some (_,h) := t.joins.find? (·.1 == e.getAppFn) then return ← arrived h e.appArg! s t.run
  if e.isAppOf ``Link.leave then
    if (← tabled? (e.getArg! 0)).isSome then return ← tableTurn lists e s
    if (← listed? (e.getArg! 0)).isSome then return ← grownTurn lists.now e s
    if !lists.now.isEmpty then if let some h ← besideTurn? lists.now e s then return h
  if e.isAppOfArity ``Tx.returnBytes 1 then
    let (to,is) ← bytesProof views cd e.appArg!
    return ← within to (← mkAppM ``Link.returns #[cd,s,is])
  if let some bs := thrown? e then
    let (to,is) ← bytesProof views cd bs
    return ← within to (← mkAppM ``Link.throws #[cd,s,is])
  if e.isAppOfArity ``Link.abort 3 && !lists.now.isEmpty then return mkApp4 (mkConst ``Link.aborts_over) cd s (e.getArg! 1) e.appArg!
  if [``deploy,``Link.leave,``Tx.relay,``Tx.bubble,``Tx.destroy,``Link.abort].any e.isAppOf then return ← mkEqRefl (mkApp2 e cd s)
  if let some (e,rule) ← guarding e then
    let h ← linkAction cd hash eq lists s e run
    return mkAppN rule #[cd,s,(← inferType h).appArg!,h]
  if e.isAppOf ``Link.loop || e.isAppOf ``Link.filled then
    return ← linkLoop go cd lists s src e run
  if e.isAppOfArity ``Link.joined 4 then
    let #[type,_,after,arms] := e.getAppArgs | throwError "expected two paths that meet"
    let some (t,all) ← Track.here run ``DAG.Flow.branch | throwError "no rule for paths that meet here"
    let #[v,_,ex,k,env,_,i,a,b,p] := all | throwError "expected a branch"
    let inst ← synthInstance (← mkAppM ``Carried #[type])
    let count ← stateSize type
    -- The words of the join are the last ones that its arms bind.
    let bound := (← #[a,b].mapM fun p => return (← unsafe evalExpr DAG.Flow (mkConst ``DAG.Flow) p).binds).toList.flatten
    let hi := bound.foldl (fun m j => max m (j+1)) 0
    let mid := hi - count
    let lo := bound.foldl min mid
    let same ← mkEqRefl (mkConst ``Bool.true)
    let rule := mkAppN (mkConst ``Link.met)
      (#[type,inst,cd,s,after,arms,v,ex,i,a,b,p,k,env] ++ #[lo,mid,count].map mkRawNatLit ++ #[same,same])
    let .forallE _ hb (.forallE _ hr _ _) _ ← inferType rule | throwError "expected a rule"
    let proved (goal : Expr) (n : Nat) (go : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
      let h ← forallBoundedTelescope goal n fun xs goal => do
        mkLambdaFVars xs (← mkExpectedTypeHint (← go xs goal) goal)
      hoist (← unused (t.part ++ `part)) goal h
    let hb ← proved hb 3 fun xs goal =>
      linkAction cd hash eq lists s (arms.beta #[xs[0]!]) (some {t with run := goal.appArg!, count := 1, joins := (xs[0]!,xs[2]!)::t.joins})
    let hr ← proved hr 2 fun xs goal => do
      let words := (List.range' mid count).map fun j => mkApp (mkConst ``wordOf) (.app xs[0]! (mkRawNatLit j))
      linkAction cd hash eq lists xs[1]! (onState after #[← stateFrom type words]) (some {t with run := goal.appArg!, count := 1})
    return mkApp2 rule hb hr
  if e.isAppOfArity ``Link.asked 3 then
    let k := e.appArg!
    let (R,h) ← withLocalDeclD `d (toTypeExpr (List Nat)) fun d => withLocalDeclD `w (mkConst ``Nat) fun w =>
      withLocalDeclD `s (mkConst ``Own) fun s => do
        let after ← match run with
          | some t => afterCall t.run d w s
          | none => pure none
        let src := k.beta #[w,d]
        let h ← continueAction go cd lists s src (do some {← run with run := ← after, count := (← run).count+1})
        return (← mkLambdaFVars #[d,w,s] (← inferType h).appArg!,← mkLambdaFVars #[d,w,s] h)
    unless plainInput (e.getArg! 1) && lists.now.isEmpty do
      let (to,is) ← bytesProof views cd (e.getArg! 1)
      return ← within to (mkAppN (mkConst ``Link.sends) #[cd,s,e.getArg! 0,e.getArg! 1,to,is,k,R,h])
    return mkAppN (mkConst ``Link.asks) #[cd,s,e.getArg! 0,e.getArg! 1,k,R,h]
  if e.isAppOfArity ``Link.made 4 then
    let k := e.appArg!
    let here ← Track.here run ``DAG.Flow.create
    let (R,h) ← withLocalDeclD `d (toTypeExpr (List Nat)) fun d => withLocalDeclD `w (mkConst ``Nat) fun w =>
      withLocalDeclD `s (mkConst ``Own) fun s => do
        let on := here.map fun (t,all) =>
          {t with run := goOn all all[10]! (mkApp3 (mkConst ``DAG.bindWord) all[4]! all[9]! w) s d}
        let h ← linkAction cd hash eq lists s (k.beta #[w,d]) on
        return (← mkLambdaFVars #[d,w,s] (← inferType h).appArg!,← mkLambdaFVars #[d,w,s] h)
    return mkAppN (mkConst ``Link.makes) #[cd,s,e.getArg! 0,e.getArg! 1,e.getArg! 2,k,R,h]
  if let some b ← actionBody? ``Tx e then return ← linkAction cd hash eq lists s b run
  linkEffect go cd hash eq lists s src e run

/-- A word procedure has a closed interface. Its arguments and every
    component of its result can each occupy one word. -/
partial def wordResult (t : Expr) : MetaM Bool := do
  let t ← whnf t
  if t.isAppOfArity ``Prod 2 then
    return (← wordResult (t.getArg! 0)) && (← wordResult t.appArg!)
  return t.isConstOf ``Nat

def valueHelper (info : ConstantInfo) : MetaM Bool := do
  unless info.levelParams.isEmpty && info.type.isForall do return false
  forallTelescope info.type fun xs result => do
    unless ← wordResult result do return false
    xs.allM fun x => do return (← whnf (← inferType x)).isConstOf ``Nat

/-- A pure action may close over the caller's calldata. The equation
    keeps the context under the lift and quantifies over each array as
    a value, so neither a live region nor a caller slot escapes. -/
def actionHelper (info : ConstantInfo) : MetaM Bool := do
  unless info.levelParams.isEmpty && info.type.isForall &&
      info.type.getForallBody.isAppOfArity ``Surface.Pure 1 do return false
  let some value := info.value? | return false
  let body := value.getLambdaBody
  unless body.isAppOfArity ``Surface.StdDo.run 2 || body.isAppOfArity ``Surface.Pure.withCall 2 do
    return false
  forallTelescope info.type fun xs _ => xs.allM fun x => do
    let t ← FromPure.parameterType (← inferType x)
    return t.isConstOf ``Nat || FromPure.isCells t

private def mentionsArray (t : Expr) : Bool :=
  (t.find? (·.isAppOfArity ``Array 1)).isSome

/-- The pure scheduling pass cannot unfold aliases. Defer uncertain
    Pure signatures to linkHelper, which checks the actual types. -/
def arrayInterface (t : Expr) : Bool :=
  let rec words : Expr → Bool
    | .app (.app (.const ``Prod _) a) b => words a && words b
    | .app (.const ``List _) a => words a
    | x => x.isConstOf ``Nat || x.isConstOf ``Unit
  let result := t.getForallBody
  if !result.isAppOfArity ``Surface.Pure 1 then mentionsArray t else
    !words result.appArg! || (t.find? fun x => x.isForall && !x.bindingDomain!.isConstOf ``Nat).isSome

private partial def arrayResult (t : Expr) : MetaM Bool := do
  let t ← whnfD t
  if t.isAppOfArity ``Prod 2 then
    return (← arrayResult (t.getArg! 0)) || (← arrayResult t.appArg!)
  return mentionsArray t

private def hasArrayInterface (xs : Array Expr) (type : Expr) : MetaM Bool := do
  unless type.isAppOfArity ``Surface.Pure 1 do return false
  for x in xs do
    if FromPure.isCells (← FromPure.parameterType (← inferType x)) then return true
  arrayResult type.appArg!

/-- Only saturated applications with a checked source equation can be
    projected. Simp also visits constants and partially applied heads. -/
def actionCall? (env : Environment) (e : Expr) : Option Name := do
  let .str n kind ← e.getAppFn.constName? | none
  _root_.guard (kind == "call" || kind == "body")
  let src ← env.find? (n ++ `link0)
  _root_.guard (src.type.getNumHeadForalls == e.getAppNumArgs)
  if kind == "body" then
    let body ← env.find? (n ++ `body)
    if body.type.getForallBody.isAppOf ``Tx && env.contains (n ++ `handoff) then some n else none
  else
    let h ← env.find? (n ++ `call_eq)
    if h.type.getNumHeadForalls == e.getAppNumArgs && env.contains (n ++ `link1) then some n else none

/-- Apply the checked procedure to the caller's continuation before
    simplifying its operands. This keeps the array result typed even if
    it is passed directly into another procedure. -/
private def atContinuation (env : Environment) (methods : Simp.Methods) (e : Expr) :
    Simp.SimpM Simp.Step := do
  unless e.isAppOfArity ``Bind.bind 6 && (e.getArg! 0).isConstOf ``Tx &&
      (e.getArg! 3) == toTypeExpr (List Nat) do return ← methods.pre e
  let x := e.getArg! 4
  let some n := actionCall? env x | return ← methods.pre e
  let link := n ++ `handoff
  unless env.contains link do return ← methods.pre e
  let proof := mkApp (mkAppN (mkConst link) x.getAppArgs) e.appArg!
  let some (_,_,to) := (← inferType proof).eq? | throwError "expected a procedure handoff"
  return .visit {expr := to, proof? := some proof}

private def openCall (env : Environment) (methods : Simp.Methods) (e : Expr) : Simp.SimpM Simp.Step := do
  let some n := actionCall? env e | methods.post e
  let args := e.getAppArgs
  let body ← FromPure.holdArguments n (← get).numSteps args (← getConstInfo (n ++ `body))
  if e.isAppOf (n ++ `body) then return .visit body
  let site := mkAppN (mkConst (n ++ `call_eq)) args
  let inline := mkAppN (mkConst (n ++ `link0)) args
  let h ← mkEqTrans (← mkEqSymm site) inline
  return .visit (← Simp.mkEqTransOptProofResult (some h) true body)

/-- Check the conversion of each array procedure once at symbolic
    bounded inputs. A helper requiring extra facts from its particular
    caller keeps the original typed handoff. -/
private def linkArrayWords (space : Name) (args : Array Expr) (body : Expr)
    (ctx : Simp.Context) (methods : Simp.Methods) : MetaM Unit := do
  let domains ← args.mapM fun x => do
    let t ← inferType x
    let words := FromPure.isCells (← FromPure.parameterType t)
    return (words, if words then mkApp (mkConst ``Array [0]) (mkConst ``U256) else t)
  withLocalDeclsDND (domains.map fun (_,t) => (`arg,t)) fun params => do
    let decoded := params.zipWith (fun x (words,_) =>
      if words then mkApp (mkConst ``FromPure.values) x else x) domains
    let start := body.replaceFVars args decoded
    -- A returned tuple may supply the next bounded table write.
    -- Use its checked equation before asking for the word bound.
    let env ← getEnv
    let (opened,_) ← Simp.main start ctx (methods := {methods with
      pre := atContinuation env methods, post := openCall env methods})
    let some words ← observing? (FromPure.wordLoops opened.expr) | return
    let r ← opened.mkEqTrans words
    let label := space ++ `words
    let value := ShareCommon.shareCommon' (← mkLambdaFVars params r.expr)
    addDecl (.defnDecl {name := label, type := ← inferType value, value, levelParams := [],
                        hints := .regular 0, safety := .safe})
    modifyEnv (addNoncomputable · label)
    let lhs := mkAppN (mkConst (space ++ `continuation)) decoded
    let type ← mkForallFVars params (← mkEq lhs (mkAppN (mkConst label) params))
    let proof ← mkLambdaFVars params (← r.getProof)
    if let some e ← addWithin (.thmDecl {name := space ++ `words_eq, type, value := proof,
                                          levelParams := []}) then throw e

/-- A value array belongs to the containing buffer. Normalize a helper
    once at a symbolic continuation, without assuming the caller's layout
    or the length of a table. Nested handoffs use earlier equations. -/
private def linkArray (space : Name) (xs : Array Expr) (type body : Expr)
    (ctx : Simp.Context) (methods : Simp.Methods) : MetaM Unit := do
  let env ← getEnv
  withLocalDeclD `resume (← mkArrow type (mkConst ``Link.Entry)) fun k => do
    -- Retain the lane equations under funext. Converting a projected
    -- tuple by reduction can otherwise evaluate the enclosing loop.
    let ctx ← ctx.setConfig {ctx.config with implicitDefEqProofs := false}
    let start ← mkAppM ``Bind.bind #[body,k]
    let (r,_) ← Simp.main start ctx (methods := {methods with pre := atContinuation env methods})
    let args := xs.push k
    let label := space ++ `continuation
    let value := ShareCommon.shareCommon' (← mkLambdaFVars args r.expr)
    addDecl (.defnDecl {name := label, type := ← inferType value, value, levelParams := [],
                        hints := .regular 0, safety := .safe})
    modifyEnv (addNoncomputable · label)
    let call := mkAppN (mkConst (space ++ `body)) xs
    let claim ← mkForallFVars args (← mkEq (← mkAppM ``Bind.bind #[call,k]) (mkAppN (mkConst label) args))
    let proof ← mkLambdaFVars args (← r.getProof)
    if let some e ← addWithin (.thmDecl {name := space ++ `handoff, type := claim,
                                          value := proof, levelParams := []}) then throw e
    linkArrayWords space args r.expr ctx methods

/-- Record the caller before making the inline projection used by the
    graph backend. Calls use a checked local program or a typed array body,
    including in the body of a turn. The inline proof uses the same actual
    arguments on both sides of the callee's equation. -/
def projectRegion (space : Name) (xs : Array Expr) (lhs : Expr) (r : Simp.Result)
    (ctx : Simp.Context) (methods : Simp.Methods) : MetaM Simp.Result := do
  let env ← getEnv
  let procedure? := actionCall? env
  unless (r.expr.find? fun e => (procedure? e).isSome).isSome do return r
  let region := space ++ `region
  let checked := space ++ `region_eq
  let value := ShareCommon.shareCommon' (← mkLambdaFVars xs r.expr)
  addDecl (.defnDecl {name := region, type := ← inferType value, value, levelParams := [],
                      hints := .regular 0, safety := .safe})
  modifyEnv (addNoncomputable · region)
  let type ← mkForallFVars xs (← mkEq lhs (mkAppN (mkConst region) xs))
  let proof ← mkLambdaFVars xs (← r.getProof)
  if let some e ← addWithin (.thmDecl {name := checked, type, value := proof, levelParams := []}) then throw e
  -- Keep checked continuations in each parent definition. Only the
  -- projection into the shared memory layout opens them.
  let pre (e : Expr) : Simp.SimpM Simp.Step := do
    if let some (.str n "continuation") := e.getAppFn.constName? then
      if let some h := env.find? (n ++ `handoff) then
        if e.getAppNumArgs == h.type.getNumHeadForalls then
          if env.contains (n ++ `words_eq) then return .continue
          let f ← getConstInfo (n ++ `continuation)
          return .visit (← FromPure.holdArguments n (← get).numSteps e.getAppArgs f)
    atContinuation env methods e
  let (expanded,_) ← Simp.main r.expr ctx (methods := {methods with pre, post := openCall env methods})
  return {expr := expanded.expr,proof? := some (← mkEqTrans (mkAppN (mkConst checked) xs) (← expanded.getProof))}

private def recordHelper (space : Name) (xs : Array Expr) (lhs : Expr) (r : Simp.Result)
    (action : Bool) : MetaM Name := do
  let link := space ++ `link0
  let body := space ++ `body
  let value := ShareCommon.shareCommon' (← mkLambdaFVars xs r.expr)
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  addDecl (.defnDecl {name := body, type := ← inferType value, value, hints, levelParams := [], safety := .safe})
  if !action then modifyEnv (wordBodies.addEntry · body)
  let type ← mkForallFVars xs (← mkEq lhs (mkAppN (mkConst body) xs))
  let value := ShareCommon.shareCommon' (← mkLambdaFVars xs (← r.getProof))
  if let some e ← addWithin (.thmDecl {name := link, type, value, levelParams := []}) then throw e
  return link

private def viewed {α : Type} (f : Surface.Pure α) : Tx α := View.toTx (liftM f)

/-- A typed method still uses Pure at the first equation. Expose the
    ordered interpretation at a separate name when crossing the lift. -/
def linkView (name : Name) (ctx : Simp.Context) (methods : Simp.Methods) : MetaM Unit := do
  let body ← getConstInfo (name ++ `body)
  let space := name ++ `view
  if (← getEnv).contains (space ++ `link0) then return
  forallTelescope body.type fun xs type => do
    unless type.isAppOfArity ``Surface.Pure 1 && (← xs.allM fun x => do
      return (← whnf (← inferType x)).isConstOf ``Nat) do return
    unless ← wordResult type.appArg! do return
    let view := mkApp (mkConst ``viewed) type.appArg!
    let lhs ← unfoldDefinition (mkApp view (mkAppN (mkConst body.name) xs))
    let rhs ← unfoldDefinition (mkApp view (body.value!.beta xs))
    let (r,_) ← Simp.main rhs ctx (methods := methods)
    let r ← projectRegion space xs lhs r ctx methods
    discard <| recordHelper space xs lhs r true

/-- Keep scalar selectors concrete when opening a helper. Only a test
    closed over scalar arguments can be decided at the call site. In
    particular a loop bound alone does not make a word a selector. -/
private def heldMask (xs : Array Expr) (body : Expr) : MetaM Nat := do
  let env ← getEnv
  let scalars ← xs.mapM fun x => do
    return (← FromPure.parameterType (← inferType x)).isConstOf ``Nat
  let selectors ← IO.mkRef ({} : FVarIdSet)
  let mark (e : Expr) : MetaM Unit := do
    if e.hasLooseBVars || !e.hasFVar then return
    let vars := (collectFVars {} e).fvarIds
    for x in xs, scalar in scalars do
      if !scalar && vars.contains x.fvarId! then return
    selectors.modify fun s => vars.foldl (fun acc v => acc.insert v) s
  body.forEach fun e => do
    if e.isAppOfArity ``_root_.ite 5 || e.isAppOfArity ``_root_.dite 5 then
      mark (e.getArg! 1)
    else if e.isAppOfArity ``Tarn.choose 3 || e.isAppOfArity ``decision 3 ||
        e.isAppOfArity ``Decidable.decide 2 then
      mark (e.getArg! 0)
    else if e.isAppOfArity ``Surface.StdDo.uncheckedRead 4 || e.isAppOfArity ``getElem! 8 then
      let table := e.appFn!.appArg!
      unless table.hasFVar || table.hasLooseBVars do mark e.appArg!
    else if let some n := actionCall? env e then
      -- Helpers are linked leaves first. Preserve a selector passed
      -- through a wrapper even when the wrapper has no test of its own.
      let some child := env.find? (n ++ `heldMask) | return
      let some bits := child.value!.rawNatLit? | return
      let mut t := (← getConstInfo (n ++ `link0)).type
      for x in e.getAppArgs, j in [:e.getAppNumArgs] do
        if !bits.testBit j && (← FromPure.parameterType t.bindingDomain!).isConstOf ``Nat then mark x
        t := t.bindingBody!
  let mut bits := 0
  for x in xs, scalar in scalars, j in [:xs.size] do
    if scalar && !(← selectors.get).contains x.fvarId! then bits := bits ||| (1 <<< j)
  return bits

/-- Normalize the helper at symbolic arguments. The generated equation is
    used at each call under bind, including calls within a loop turn. -/
def linkHelper (entry helper : Name) (lifted : Bool) (ctx : Simp.Context) (methods : Simp.Methods)
    (hold : Option (Nat × (Name → MetaM Bool)) := none) : MetaM Name := do
  let info ← getConstInfo helper
  let space := entry ++ `procedures ++ helper
  let link := space ++ `link0
  if (← getEnv).contains link then return link
  forallTelescope info.type fun xs type => do
    -- Typed dispatch still has a Pure bind here. For an entry lifted
    -- as a whole, FromPure.bind supplies a Tx action for each operand.
    let action := type.isAppOfArity ``Surface.Pure 1
    let atCall (e : Expr) := if lifted && action then mkApp2 (mkConst ``FromPure.action) type.appArg! e else e
    let lhs := atCall (mkAppN (mkConst helper) xs)
    let (r,_) ← Simp.main (atCall (info.value!.beta xs)) ctx (methods := methods)
    -- Array helpers can pass a live array straight to another helper.
    -- Delay this projection until the enclosing storage layout is known.
    -- A scalar result may still carry a local table through an
    -- unlowered range. It needs the caller continuation to specialize
    -- that range before the memory pass can bind its writes.
    let own ← if lifted then hasArrayInterface xs type else pure false
    let handoff := own || (lifted && action && mentionsArray r.expr &&
      (r.expr.find? (·.isAppOf ``ForIn.forIn)).isSome)
    let r ← if lifted && action && !handoff then
        projectRegion space xs lhs r ctx methods
      else pure r
    let h ← recordHelper space xs lhs r action
    if handoff then
      linkArray space xs type.appArg! r.expr ctx methods
      if let some (id,large) := hold then
        if own && (← large space) then
          let mask ← heldMask xs r.expr
          addDecl (.defnDecl {name := space ++ `heldMask, type := mkConst ``Nat,
                              value := mkRawNatLit mask, levelParams := [], hints := .regular 0, safety := .safe})
          addDecl (.defnDecl {name := space ++ `heldId, type := mkConst ``Nat,
                              value := mkRawNatLit id, levelParams := [], hints := .regular 0, safety := .safe})
    return h

end Tarn.Read
