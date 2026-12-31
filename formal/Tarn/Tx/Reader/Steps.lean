import Tarn.Tx.Reader.Arms

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-- The words after the steps `p` of a buffer that is opened, if they have no
    test and no loop, and for each copy of a reply `ex` its length, the steps
    after it and the words there. -/
private def afterSteps (v cd ex e p : Expr) : MetaM (Option (Expr × Array (Expr × Expr × Expr))) := do
  let fill (e bs : Expr) : MetaM Expr := mkAppM ``DAG.lay #[e,bs]
  let mut e ← mkAppM ``DAG.fill #[e,natList []]
  let mut p := p
  let mut copies := #[]
  repeat
    let xs := p.getAppArgs
    let word (e x : Expr) := (mkApp2 v e x).headBeta
    let old := mkApp (mkConst ``DAG.contents) e
    let bytes (off len : Expr) := mkApp3 (mkConst ``bytesAt) (mkApp (mkConst ``Call.data) (mkApp (mkConst ``TxCall.toCall) cd)) (word e off) (word e len)
    match p.getAppFn.constName? with
    | some ``DAG.Grow.done => return some (e,copies)
    | some ``DAG.Grow.put => e ← fill e (appended old (mkApp2 (mkConst ``Tarn.bytesOf) (mkNatLit 32) (word e xs[0]!)))
    | some ``DAG.Grow.bytes => e ← fill e (appended old (appended (bytes xs[0]! xs[1]!) (mkApp (mkConst ``Tx.padding) (word e xs[1]!))))
    | some ``DAG.Grow.raw => e ← fill e (appended old (bytes xs[0]! xs[1]!))
    | some ``DAG.Grow.part => e ← fill e (appended old (mkApp2 (mkConst ``Tarn.bytesOf) xs[0]! (word e xs[1]!)))
    | some ``DAG.Grow.reply =>
      let n := word e xs[1]!
      e ← fill e (appended old (mkApp3 (mkConst ``DAG.Replied) xs[0]! n (mkApp (mkConst ``Extra.ret) ex)))
      copies := copies.push (n,xs.back!,e)
    | _ => return none
    p := xs.back!
  return none

private theorem copied_all (d : List Nat) (r : Run) : (if d.length % W ≤ d.length then r else .halts) = r :=
  ite_eq_left (Nat.mod_le _ _)

/-- The run `r` after a copy of `n` bytes of the reply `d`. -/
private def copying (n d r : Expr) : MetaM Expr := do
  let len := mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) d
  mkAppOptM ``_root_.ite #[none,← mkAppM ``LE.le #[n,len],mkApp2 (mkConst ``Nat.decLe) n len,r,
    mkApp (mkConst ``RunWith.halts) (toTypeExpr (List Nat))]

/-- The replies that some bytes have parts of, one for each part. -/
partial def copiesIn (bits : Expr) : List Expr :=
  if bits.isAppOfArity ``Link.Bit.reply 3 then [bits.appArg!]
  else if bits.isApp then copiesIn bits.appFn! ++ copiesIn bits.appArg! else []

/-- What is handed over with the words `lead`. -/
private def builtBytes (v e lead : Expr) : Expr :=
  appended (mkApp2 (mkConst ``DAG.Lead.bytes) (mkApp v e).headBeta lead) (mkApp (mkConst ``DAG.contents) e)

/-- Where the graph's run is at its next test or call: the step there with what
    it takes, how to go on from it, the run and, if words were read before
    it, why the run is the same. -/
structure Step where
  step : Name
  all : Array Expr
  go : Expr → Expr → Expr → Expr → Expr
  run : Expr
  same : Option Expr := none

def eqTrans (a b c h g : Expr) : Expr := mkAppN (mkConst ``Eq.trans [1]) #[mkConst ``Run,a,b,c,h,g]

/-! What the graph's run does before a test or call. A proof by `rfl` where it
is used would have the kernel ask first whether the words bound before and
after are the same, and it would compute all of them to say no. -/

section
variable (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (k : DAG.Tail) (e : Kernel.Env) (s : Own)

private theorem past_read (q j p) :
    (DAG.Flow.read q j p).eval v cd ex k e s = p.eval v cd ex k (DAG.bindWord e j (q.get cd s ex (v e))) s := rfl
private theorem past_arg (i j p) :
    (DAG.Flow.arg i j p).eval v cd ex k e s = p.eval v cd ex k (DAG.bindWord e j (Tarn.Tx.wordAt ex.args i)) s := rfl
private theorem past_alias (y j p) :
    (DAG.Flow.alias y j p).eval v cd ex k e s = p.eval v cd ex k (DAG.bindWord e j (v e y % W)) s := rfl
private theorem past_method (p) : (DAG.Flow.method p).eval v cd ex k e s = p.eval v cd ex k e s := rfl
private theorem past_pass : DAG.Flow.pass.eval v cd ex k e s = k e s := rfl
/-- Where paths meet and nothing follows, as at the end of an arm of another
    join. The arms go on with `k` itself and not with the empty rest. -/
theorem past_branch (i a b) : (DAG.Flow.branch i a b .pass).eval v cd ex k e s =
    if v e i = 0 then b.eval v cd ex k e s else a.eval v cd ex k e s := rfl
/-- By `rfl` where it is used the kernel would unfold the turn, and follow both
    ways of each join in it to the end of the turn. -/
theorem past_loop (h b p) : (DAG.Flow.loop h b p).eval v cd ex k e s =
    h.eval v (DAG.Flow.eval v cd ex b) (DAG.Flow.eval v cd ex p k) e s := rfl
theorem past_choose (i a b) : (DAG.Flow.choose i a b).eval v cd ex k e s =
    if v e i = 0 then b.eval v cd ex k e s else a.eval v cd ex k e s := rfl
theorem past_require (i bs p) : (DAG.Flow.require i bs p).eval v cd ex k e s =
    if v e i = 0 then .reverts bs else p.eval v cd ex k e s := rfl
-- The same in an open buffer.
theorem past_fork (i a b) : (DAG.Grow.fork i a b).eval v cd ex k e s =
    if v e i = 0 then b.eval v cd ex k e s else a.eval v cd ex k e s := rfl
theorem past_need (i bs p) : (DAG.Grow.require i bs p).eval v cd ex k e s =
    if v e i = 0 then .reverts bs else p.eval v cd ex k e s := rfl
private theorem past_hash (e2 : Kernel.Env) (x y b l j p)
    (h : ∀ k : DAG.Tail, b.eval v cd ex k (DAG.fill e []) s = k e2 s) :
    (DAG.Flow.built x y b l (.hash j) p).eval v cd ex k e s =
      p.eval v cd ex k (DAG.refill (DAG.bindWord e2 j (cd.chain.hash (l.bytes (v e2) ++ DAG.contents e2) % W)) e.arr) s := h _

/-! After a loop that writes a list the run is one of the steps of an open
buffer, whose end is this. `e0` is from before the buffer was opened. -/

def closes (l : DAG.Lead) (o : DAG.Out) (p : DAG.Flow) (e0 : Kernel.Env) : DAG.Tail :=
  DAG.Out.eval v cd ex (fun e => l.bytes (v e) ++ DAG.contents e) o fun d e =>
    DAG.Flow.eval v cd {ex with ret := d} p k (DAG.refill e e0.arr)

private theorem past_built (x y b l o p) :
    (DAG.Flow.built x y b l o p).eval v cd ex k e s =
      b.eval v cd ex (closes v cd ex k l o p e) (DAG.fill e []) s := rfl

private theorem past_poke (d i n a x p) :
    (DAG.Grow.poke d i n a x p).eval v cd ex k e s =
      p.eval v cd ex k (DAG.refill e (DAG.setRegion e.arr d
        (DAG.splice (e.arr d) (32 * v e i) (bytesOf 32 (v e x))))) s := rfl

private theorem past_growing (h : DAG.Head) (z w b p) :
    (DAG.Grow.loop h z w b p).eval v cd ex k e s =
      DAG.grow (fun m ys bs us next =>
        b.run v cd ex
          (fun e' => p.eval v cd ex k (DAG.refill (h.env e m (h.js.map e'.word)) (DAG.topped (DAG.contents e') (DAG.unders e'))))
          (fun e' => next (h.js.map e'.word) (DAG.contents e') (DAG.unders e'))
          (DAG.refill (h.env e m ys) (DAG.topped bs us)))
        (fun ys bs us => p.eval v cd ex k (DAG.refill (h.env e (v e h.count) ys) (DAG.topped bs us)))
        (v e h.count) (v e h.count) (h.xs.map (v e)) (DAG.contents e) (DAG.unders e) s := rfl

private theorem past_get (q j p) :
    (DAG.Grow.read q j p).eval v cd ex k e s = p.eval v cd ex k (DAG.bindWord e j (q.get cd s ex (v e))) s := rfl
private theorem past_put (x z p) :
    (DAG.Grow.put x z p).eval v cd ex k e s = p.eval v cd ex k (DAG.lay e (DAG.contents e ++ bytesOf 32 (v e x))) s := rfl
private theorem past_bytes (a n y z p) : (DAG.Grow.bytes a n y z p).eval v cd ex k e s =
    p.eval v cd ex k (DAG.lay e (DAG.contents e ++ (bytesAt cd.data (v e a) (v e n) ++ Tx.padding (v e n)))) s := rfl
private theorem past_raw (a n z p) : (DAG.Grow.raw a n z p).eval v cd ex k e s =
    p.eval v cd ex k (DAG.lay e (DAG.contents e ++ bytesAt cd.data (v e a) (v e n))) s := rfl
private theorem past_part (n x y z p) : (DAG.Grow.part n x y z p).eval v cd ex k e s =
    p.eval v cd ex k (DAG.lay e (DAG.contents e ++ bytesOf n (v e x))) s := rfl
/-- The same for the upper of two lists. `p` goes on with the one under it. -/
def closesUpper (l : DAG.Lead) (o : DAG.Out) (p : DAG.Grow) : DAG.Tail :=
  DAG.Out.eval v cd ex (fun e => l.bytes (v e) ++ DAG.contents e) o fun d e =>
    DAG.Grow.eval v cd {ex with ret := d} p k (DAG.refill e (DAG.unders e))

private theorem past_closed (n l j p) (e0 : Kernel.Env) :
    (DAG.Grow.done n).eval v cd ex (closes v cd ex k l (.hash j) p e0) e s =
      p.eval v cd ex k (DAG.refill (DAG.bindWord e j (cd.chain.hash (l.bytes (v e) ++ DAG.contents e) % W)) e0.arr) s := rfl
private theorem past_upper (n l j p) :
    (DAG.Grow.done n).eval v cd ex (closesUpper v cd ex k l (.hash j) p) e s =
      p.eval v cd ex k (DAG.refill (DAG.bindWord e j (cd.chain.hash (l.bytes (v e) ++ DAG.contents e) % W)) (DAG.unders e)) s := rfl
end

/-- What runs `p`, a flow or the steps of an open buffer. -/
def evalOf (p : Expr) : Expr :=
  mkConst (if p.getAppFn.constName?.any (``DAG.Grow).isPrefixOf then ``DAG.Grow.eval else ``DAG.Flow.eval)

/-- The graph's run `t` at its next test or call. `Flow.eval` is stepped here
    and not by `whnf`, which loses the sharing of the words. With `ends`
    it stops at the end of an arm too, and with `loops` where a buffer opens
    for a loop. -/
partial def stepRun (t : Expr) (ends := false) (loops := false) : MetaM (Option Step) := do
  unless t.isAppOfArity ``DAG.Flow.eval 7 || t.isAppOfArity ``DAG.Grow.eval 7 do return none
  let #[v,cd,ex,p,k,e,s] := t.getAppArgs | return none
  let p ← if p.isAppOf ``DAG.Entry.body then whnf p else pure p
  let go p k e s := mkAppN (evalOf p) #[v,cd,ex,p,k,e,s]
  let word x := (mkApp2 v e x).headBeta
  let bind j a := mkApp3 (mkConst ``DAG.bindWord) e j a
  let .const c _ := p.getAppFn | return none
  let xs := p.getAppArgs
  if ends && (c == ``DAG.Flow.alias || c == ``DAG.Flow.pass) then return some {step := c, all := #[v,cd,ex,k,e,s,p], go, run := t}
  let past (law : Name) (to : Expr) (own : Array Expr) : MetaM (Option Step) := do
    let some r ← stepRun to ends loops | return none
    let h := mkAppN (mkConst law) (#[v,cd,ex,k,e,s] ++ own)
    return some {r with same := some ((r.same.map (eqTrans t to r.run h)).getD h)}
  let fill (more : Expr) := do mkAppM ``DAG.lay #[e,appended (mkApp (mkConst ``DAG.contents) e) more]
  let data (off len : Expr) := mkApp3 (mkConst ``bytesAt) (mkApp (mkConst ``Call.data) (mkApp (mkConst ``TxCall.toCall) cd)) (word off) (word len)
  let hashed (e bs j : Expr) : MetaM Expr := do
    let hash := mkApp2 (mkConst ``Chain.hash) (mkApp (mkConst ``Call.chain) (mkApp (mkConst ``TxCall.toCall) cd)) bs
    return mkApp3 (mkConst ``DAG.bindWord) e j (← mkAppM ``HMod.hMod #[hash,mkConst ``W])
  let back (e e0 : Expr) : MetaM Expr := do mkAppM ``DAG.refill #[e,← mkAppM ``Kernel.Env.arr #[e0]]
  match c with
  | ``DAG.Grow.read =>
    let a := mkAppN (mkConst ``DAG.Read.get) #[cd,s,ex,(mkApp v e).headBeta,xs[0]!]
    past ``past_get (go xs[2]! k (bind xs[1]! a) s) xs
  | ``DAG.Grow.put => past ``past_put (go xs[2]! k (← fill (mkApp2 (mkConst ``Tarn.bytesOf) (mkNatLit 32) (word xs[0]!))) s) xs
  | ``DAG.Grow.bytes =>
    past ``past_bytes (go xs[4]! k (← fill (appended (data xs[0]! xs[1]!) (mkApp (mkConst ``Tx.padding) (word xs[1]!)))) s) xs
  | ``DAG.Grow.raw => past ``past_raw (go xs[3]! k (← fill (data xs[0]! xs[1]!)) s) xs
  | ``DAG.Grow.part => past ``past_part (go xs[4]! k (← fill (mkApp2 (mkConst ``Tarn.bytesOf) xs[0]! (word xs[1]!))) s) xs
  | ``DAG.Grow.require => return some {step := ``DAG.Flow.require, all := #[v,cd,ex,k,e,s] ++ xs, go, run := t}
  | ``DAG.Grow.fork => return some {step := ``DAG.Flow.choose, all := #[v,cd,ex,k,e,s] ++ xs, go, run := t}
  | ``DAG.Grow.look => return some {step := ``DAG.Flow.look, all := #[v,cd,ex,k,e,s] ++ xs, go, run := t}
  | ``DAG.Grow.said => return some {step := ``DAG.Flow.reply, all := #[v,cd,ex,k,e,s] ++ xs, go, run := t}
  | ``DAG.Grow.done =>
    let upper := k.isAppOfArity ``closesUpper 7
    unless upper || k.isAppOfArity ``closes 8 do return none
    let own := k.getAppArgs
    let (k,l,o,q) := (own[3]!,own[4]!,own[5]!,own[6]!)
    -- An environment with the regions that are left then.
    let e0 ← if upper then mkAppM ``DAG.refill #[e,mkApp (mkConst ``DAG.unders) e] else pure own[7]!
    let bs := builtBytes v e l
    if o.isAppOf ``DAG.Out.hash then
      let to := go q k (← back (← hashed e bs o.appArg!) e0) s
      let some r ← stepRun to ends loops | return none
      let h := mkAppN (mkConst (if upper then ``past_upper else ``past_closed))
        (#[v,cd,ex,k,e,s,xs[0]!,l,o.appArg!,q] ++ if upper then #[] else #[e0])
      return some {r with same := some ((r.same.map (eqTrans t to r.run h)).getD h)}
    -- As the step of a whole buffer, where nothing is left to write.
    let none_ := mkRawNatLit 0
    return some {step := ``DAG.Flow.built, all := #[v,cd,ex,k,e,s,none_,none_,p,l,o,q,bs,e0], go, run := t}
  | ``DAG.Flow.method => past ``past_method (go xs[0]! k e s) xs
  | ``DAG.Flow.pass => past ``past_pass (mkApp2 k e s) #[]
  | ``DAG.Flow.read =>
    let a := mkAppN (mkConst ``DAG.Read.get) #[cd,s,ex,(mkApp v e).headBeta,xs[0]!]
    past ``past_read (go xs[2]! k (bind xs[1]! a) s) xs
  | ``DAG.Flow.arg =>
    let a := mkApp2 (mkConst ``Tarn.Tx.wordAt) (mkApp (mkConst ``Extra.args) ex) xs[0]!
    past ``past_arg (go xs[2]! k (bind xs[1]! a) s) xs
  | ``DAG.Flow.built =>
    let some (e2,copies) ← afterSteps v cd ex e xs[2]! | do
      let rec grows (p : Expr) : Bool :=
        if p.isAppOf ``DAG.Grow.put || p.isAppOf ``DAG.Grow.part then grows p.appArg!
        else p.isAppOf ``DAG.Grow.loop
      unless loops && (grows xs[2]! || xs[2]!.isAppOfArity ``DAG.Grow.built 7 && grows (xs[2]!.getArg! 3)) do return none
      return some {step := ``DAG.Grow.loop, all := #[v,cd,ex,k,e,s] ++ xs, go, run := t}
    let bs := builtBytes v e2 xs[3]!
    let grown ← withLocalDeclD `k (mkConst ``DAG.Tail) fun k => do
      let left := mkAppN (mkConst ``DAG.Grow.eval) #[v,cd,ex,xs[2]!,k,← mkAppM ``DAG.fill #[e,natList []],s]
      let mut is ← mkEqRefl left
      for (n,p,e) in copies do
        let on := mkAppN (mkConst ``DAG.Grow.eval) #[v,cd,ex,p,k,e,s]
        let ret := mkApp (mkConst ``Extra.ret) ex
        is ← mkEqTrans is (← mkExpectedTypeHint (← mkAppM ``copied_all #[ret,on]) (← mkEq (← copying n ret on) on))
      mkLambdaFVars #[k] (mkExpectedPropHint is (← mkEq left (mkApp2 k e2 s)))
    if xs[4]!.isAppOf ``DAG.Out.hash then
      let to := go xs[5]! k (← back (← hashed e2 bs xs[4]!.appArg!) e) s
      return ← past ``past_hash to (#[e2] ++ xs[:4].toArray ++ #[xs[4]!.appArg!,xs[5]!,grown])
    return some {step := c, all := #[v,cd,ex,k,e2,s] ++ xs ++ #[bs,e,grown], go, run := t}
  | ``DAG.Flow.alias =>
    past ``past_alias (go xs[2]! k (bind xs[1]! (← mkAppM ``HMod.hMod #[word xs[0]!,mkConst ``W])) s) xs
  | _ => return some {step := c, all := #[v,cd,ex,k,e,s] ++ xs, go, run := t}

/-- The next test of the graph's run `t`: its two runs in the order of `ite`. -/
def nextTest (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let some {step := c, all, go, ..} ← stepRun t | return none
  let #[v,cd,ex,k,e,s] := all[:6].toArray | return none
  let xs := all[6:].toArray
  let words (is : Expr) := mkApp4 (mkConst ``List.map [0,0]) (mkConst ``Nat) (mkConst ``Nat) (mkApp v e).headBeta is
  let halts := mkApp (mkConst ``RunWith.halts) (toTypeExpr (List Nat))
  match c with
  | ``DAG.Flow.write =>
    let own := mkApp4 (mkConst ``DAG.update) xs[0]! s (mkApp2 v e xs[1]!).headBeta (mkApp2 v e xs[2]!).headBeta
    return some (halts,go xs[3]! k e own)
  | ``DAG.Flow.log =>
    let entry ← mkAppM ``Log.mk #[words xs[1]!,mkApp (mkConst ``wordsBytes) (words xs[0]!)]
    return some (halts,go xs[2]! k e (← mkAppM ``Own.emit #[s,entry]))
  | ``DAG.Flow.built =>
    unless xs[4]!.isAppOf ``DAG.Out.log do return none
    let own ← mkAppM ``Own.emit #[s,← mkAppM ``Log.mk #[words xs[4]!.appArg!,xs[6]!]]
    return some (halts,go xs[5]! k (← mkAppM ``DAG.refill #[e,← mkAppM ``Kernel.Env.arr #[xs[7]!]]) own)
  | ``DAG.Flow.branch =>
    -- An arm of `Link.met` ends in `k` itself.
    let next := if xs[3]!.isConstOf ``DAG.Flow.pass then k else mkAppN (mkConst ``DAG.Flow.eval) #[v,cd,ex,xs[3]!,k]
    return some (go xs[2]! next e s,go xs[1]! next e s)
  | ``DAG.Flow.require =>
    return some (mkApp2 (mkConst ``RunWith.reverts) (toTypeExpr (List Nat)) xs[1]!,go xs[2]! k e s)
  | ``DAG.Flow.choose => return some (go xs[2]! k e s,go xs[1]! k e s)
  | ``DAG.Flow.reply =>
    let a := mkApp2 (mkConst ``replyAt) (mkApp (mkConst ``Extra.ret) ex) (mkApp2 v e xs[0]!).headBeta
    return some (go xs[2]! k (mkApp3 (mkConst ``DAG.bindWord) e xs[1]! a) s,halts)
  | _ => return none

/-- What the graph's run `t` does with the reply `d`, the status `a` and the
    state `s` of its next call. -/
def afterCall (t d a s : Expr) : MetaM (Option Expr) := do
  let some {step := c, all, ..} ← stepRun t | return none
  let #[v,cd,ex,k,e] := all[:5].toArray | return none
  let xs := all[6:].toArray
  let (e,p) ← if c == ``DAG.Flow.ask then pure (mkApp3 (mkConst ``DAG.bindWord) e xs[2]! a,xs[3]!)
    else if c == ``DAG.Flow.built && xs[4]!.isAppOf ``DAG.Out.ask then
      pure (← mkAppM ``DAG.refill #[mkApp3 (mkConst ``DAG.bindWord) e xs[4]!.appArg! a,← mkAppM ``Kernel.Env.arr #[xs[7]!]],xs[5]!)
    else return none
  let ex := mkApp3 (mkConst ``Extra.mk) d (mkApp (mkConst ``Extra.image) ex) (mkApp (mkConst ``Extra.args) ex)
  return some (mkAppN (evalOf p) #[v,cd,ex,p,k,e,s])

/-- `h : type` as the theorem `name` over what they have free. The kernel
    checks it here, within `tarn.kernelSeconds`, and lets go of what it
    computed: one theorem for a whole table would hold every method. -/
def hoist (name : Name) (type h : Expr) : MetaM Expr := do
  let c ← Closure.mkValueTypeClosure (← instantiateMVars type) (← instantiateMVars h) (zetaDelta := false)
  let (type,value) := ShareCommon.shareCommon' (c.type,c.value)
  let decl := {name, levelParams := c.levelParams.toList, type, value}
  Meta.resetCache
  if let some e ← addWithin (.thmDecl decl) then throw e
  return mkAppN (mkConst name c.levelArgs.toList) c.exprArgs

/-- The first name after `base` that nothing has. -/
def unused (base : Name) : MetaM Name := do
  let env ← getEnv
  let mut i := 1
  while env.contains (base.appendIndexAfter i) do i := i + 1
  return base.appendIndexAfter i

/-- `base`, or the first name after it that nothing has: two methods of a
    table can have the same name in two namespaces. -/
def free (base : Name) : MetaM Name := do
  if (← getEnv).contains base then unused base else return base

private partial def exposeTable (t : Expr) : MetaM (Option (Expr × Expr)) := do
  let some r ← stepRun t (loops := true) | return none
  let #[v,cd,ex,p,k,e,s] := r.run.getAppArgs | return none
  let p ← if p.isAppOf ``DAG.Entry.body then whnf p else pure p
  let law ← match p.getAppFn.constName? with
    | some ``DAG.Flow.built => pure ``past_built
    | some ``DAG.Grow.poke => pure ``past_poke
    | some ``DAG.Grow.loop => pure ``past_growing
    | _ => return none
  let h := mkAppN (mkConst law) (#[v,cd,ex,k,e,s] ++ p.getAppArgs)
  let u := (← inferType h).appArg!
  let h := r.same.elim h fun first => eqTrans t r.run u first h
  if law == ``past_growing then return some (u,h)
  let some (y,tail) ← exposeTable u | return none
  return some (y,eqTrans t u y h tail)

/-- Compare the loop body and continuation as functions. Comparing the
    results alone would let the kernel unfold every iteration. -/
private theorem growSame (a b : Nat → List Nat → List Nat → (Nat → List Nat) → Link.Grows → Own → Run)
    (p q : Link.Grows) (n r : Nat) (xs bs : List Nat) (u : Nat → List Nat) (s : Own)
    (turn : a = b) (after : p = q) :
    DAG.grow a p n r xs bs u s = DAG.grow b q n r xs bs u s := by
  subst b; subst q; rfl

private theorem growFork (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (o k : DAG.Tail)
    (e : Kernel.Env) (s : Own) (i a b) :
    (DAG.Grow.fork i a b).run v cd ex o k e s =
      if v e i = 0 then b.run v cd ex o k e s else a.run v cd ex o k e s := rfl

private theorem growPeek (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (o k : DAG.Tail)
    (e : Kernel.Env) (s : Own) (d i n a j p) :
    (DAG.Grow.peek d i n a j p).run v cd ex o k e s =
      p.run v cd ex o k (DAG.bindWord e j (DAG.cellOf (e.arr d) (v e i))) s := rfl

private theorem growNeed (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra) (o k : DAG.Tail)
    (e : Kernel.Env) (s : Own) (i d p) :
    (DAG.Grow.require i d p).run v cd ex o k e s =
      if v e i = 0 then .reverts d else p.run v cd ex o k e s := rfl

private theorem sameArms (x y : Nat) (a b c d : Run) (t : x = y) (h : a = c) (g : b = d) :
    (if x = 0 then a else b) = if y = 0 then c else d := by subst x; subst a; subst b; rfl

private theorem sameNext (next : Link.Grows) (xs ys bs : List Nat) (us : Nat → List Nat)
    (s : Own) (h : xs = ys) : next xs bs us s = next ys bs us s := by subst xs; rfl

private theorem sameWords (x y : Nat) (xs ys : List Nat) (h : x = y) (t : xs = ys) :
    x :: xs = y :: ys := by subst x; subst xs; rfl

/-- Rebuild a scalar expression with sharing by graph index, independently
    of the depth at which each use reaches that index. -/
private partial def computeWord (ctx : Array Expr) (nodes : Array Kernel.Node) (i : Nat) :
    StateT (Std.HashMap Nat (Expr × Expr)) MetaM (Option (Expr × Expr)) := do
  if let some p := (← get)[i]? then return some p
  let some nd := nodes[i]? | return none
  let atNode := mkRawNatLit i
  let apply (name : Name) (args : Array Expr) := mkAppN (mkConst name) (ctx ++ args)
  let leaf (a : Expr) := do
    let h := mkLambda `n .default (mkConst ``Nat) (← mkEqRefl a)
    return some (a,apply ``DAG.computedLeaf #[atNode,a,h])
  let result ← match nd with
    | .num n => leaf (mkRawNatLit n)
    | .wvar j => leaf (mkApp2 (mkConst ``Kernel.Env.word) ctx[4]! (mkRawNatLit j))
    | .op op args => do
      let some f := (match op with
        | .add => some ``wadd | .mul => some ``wmul | .sub => some ``wsub
        | .mulmod => some ``wmulmod | .lt => some ``wlt | .eq => some ``weq
        | .iszero => some ``wiszero | .and => some ``wand | .or => some ``wor
        | .xor => some ``wxor | .shl => some ``wshl | .shr => some ``wshr
        | _ => none) | pure none
      let mut vals := []
      let mut is' := []
      let mut h := apply ``DAG.Inputs.nil #[]
      for j in args.reverse do
        unless j < i do return none
        let some (a,p) ← computeWord ctx nodes j | return none
        let k := mkRawNatLit j
        h := apply ``DAG.Inputs.cons #[k,a,natList is',natList vals,p,h]
        vals := a::vals
        is' := k::is'
      let ok ← mkEqRefl (← mkAppM ``Option.some #[toExpr nd])
      let lt ← mkEqRefl (mkConst ``Bool.true)
      pure (some (mkAppN (mkConst f) vals.toArray,
        apply ``DAG.computedOp #[atNode,toExpr op,natList is',natList vals,ok,lt,h]))
    | _ => pure none
  if let some p := result then modify (·.insert i p)
  return result

private def computed? (nodes : Array Kernel.Node) (b : Expr) : MetaM (Option Expr) := do
  let b := b.headBeta
  let #[x,g,cd,hash,e,_,index] := b.getAppArgs | return none
  unless g.isAppOf ``DAG.Entry.nodes do return none
  let some i := (← whnf index).rawNatLit? | return none
  let ctx := #[x,g,cd,hash,e]
  let some (y,h) ← (computeWord ctx nodes i).run' {} | return none
  return some (mkAppN (mkConst ``DAG.computedAt) (ctx ++ #[index,y,← mkEqRefl (mkConst ``Bool.true),h]))

/-- Compare wide back edges one slot per declaration. Later limbs of a
    product can depend on entire earlier ones. -/
private partial def compareSlots (nodes : Array Kernel.Node) (base : Name) (xs ys : Expr) : MetaM Expr := do
  let x ← whnf xs
  let y ← whnf ys
  unless x.isAppOf ``List.cons && y.isAppOf ``List.cons do return ← mkEqRefl xs
  let a := x.appFn!.appArg!
  let b := y.appFn!.appArg!
  let proof ← computed? nodes b
  let h ← hoist (← unused (base ++ (if proof.isSome then `memo else `slot))) (← mkEq a b) (proof.getD (← mkEqRefl a))
  let t ← compareSlots nodes base x.appArg! y.appArg!
  return mkApp6 (mkConst ``sameWords) a b x.appArg! y.appArg! h t

private partial def compareTurn (nodes : Array Kernel.Node) (base : Name) (lhs rhs : Expr) : MetaM Expr := do
  let check (label : Name) (x y : Expr) := do
    hoist (← unused (base ++ label)) (← mkEq x y) (← mkEqRefl x)
  let l := lhs.headBeta
  let r := rhs.headBeta
  if r.isAppOfArity ``DAG.Grow.run 8 then
    let #[v,cd,ex,p,o,k,e,s] := r.getAppArgs | unreachable!
    if p.isAppOfArity ``DAG.Grow.next 2 && l.getAppFn.isFVar && l.getAppNumArgs == 4 then
      let ys := mkApp4 (mkConst ``List.map [0,0]) (mkConst ``Nat) (mkConst ``Nat) (mkApp v e) p.appArg!
      let xs := l.getArg! 0
      let same ← compareSlots nodes base xs ys
      return mkAppN (mkConst ``sameNext) #[l.getAppFn,xs,ys,l.getArg! 1,l.getArg! 2,l.appArg!,same]
    let law := match p.getAppFn.constName? with
      | some ``DAG.Grow.fork => some ``growFork
      | some ``DAG.Grow.peek => some ``growPeek
      | some ``DAG.Grow.require => some ``growNeed
      | _ => none
    if let some law := law then
      let h := mkAppN (mkConst law) (#[v,cd,ex,o,k,e,s] ++ p.getAppArgs)
      let to := (← inferType h).appArg!
      let proof ← compareTurn nodes base l to
      return eqTrans l to r proof (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,r,to,h])
  if l.isAppOfArity ``_root_.ite 5 && r.isAppOfArity ``_root_.ite 5 then
    let x := (l.getArg! 1).getArg! 1
    let y := (r.getArg! 1).getArg! 1
    let proof ← computed? nodes y
    let t ← hoist (← unused (base ++ (if proof.isSome then `test else `condition))) (← mkEq x y) (proof.getD (← mkEqRefl x))
    let a ← compareTurn nodes base (l.getArg! 3) (r.getArg! 3)
    let b ← compareTurn nodes base l.appArg! r.appArg!
    return mkAppN (mkConst ``sameArms) #[x,y,l.getArg! 3,l.appArg!,r.getArg! 3,r.appArg!,t,a,b]
  check `edge l r

private def extRun (compare : Expr → Expr → MetaM Expr) (n : Nat) (a b : Expr) : MetaM Expr := do
  match n with
  | 0 => compare a b
  | n+1 =>
    let type ← whnf (← inferType a)
    withLocalDeclD `arg type.bindingDomain! fun z => do
      let eq ← extRun compare n (a.beta #[z]) (b.beta #[z])
      let ty ← mkEq (mkApp a z) (mkApp b z)
      let fam ← mkLambdaFVars #[z] (← inferType (mkApp a z))
      return mkApp5 (mkConst ``funext [1,1]) type.bindingDomain! fam a b (← mkLambdaFVars #[z] (mkExpectedPropHint eq ty))

partial def agreeRun (nodes : Array Kernel.Node) (base : Name) (lhs rhs : Expr) : MetaM Expr := do
  let wh (t : Expr) := withCanUnfoldPred (fun _ c => pure (c.name != ``DAG.grow)) (whnf t)
  let l ← wh lhs
  let check (label : Name) (x y : Expr) := do
    hoist (← unused (base ++ label)) (← mkEq x y) (← mkEqRefl x)
  unless l.isAppOfArity ``DAG.grow 8 do return ← check `final lhs rhs
  let some (r,unfolded) ← exposeTable rhs | return ← check `tail lhs rhs
  let hb ← extRun (compareTurn nodes base) 6 (l.getArg! 0) (r.getArg! 0)
  let x := l.getArg! 1
  let y := r.getArg! 1
  let hr ← extRun (agreeRun nodes base) 4 x y
  let same := mkAppN (mkConst ``growSame) (#[l.getArg! 0,r.getArg! 0,x,y] ++
    l.getAppArgs.extract 2 8 ++ #[hb,hr])
  let same := eqTrans lhs r rhs same (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,rhs,r,unfolded])
  hoist (← unused (base ++ `grown)) (← mkEq lhs rhs) same

/-- A method of a table: its selector, the theorem of its link, and where the
    table names it. -/
structure Door where
  selector : Nat
  link : Name
  at_ : Syntax

/-- Where the graph's run is while the source is linked: `run`, the tests and
    calls since the last theorem, the theorem that is being proved, and the
    selectors not yet met, each with its method. -/
structure Track where
  run : Expr
  count : Nat := 0
  part : Name
  doors : Array Door := #[]
  /-- The joins around here: what stands for the rest of each, and why. -/
  joins : List (Expr × Expr) := []
  /-- Whether the source has a join. The run is then followed everywhere. -/
  whole : Bool := false

def Track.door? (t : Track) (p : Expr) : Option Door := do
  let n ← numberOf? p
  t.doors.find? (·.selector == n)

/-- The step that the graph's run is at, if it is followed everywhere. -/
def Track.here (t : Option Track) (c : Name) : MetaM (Option (Track × Array Expr)) := do
  let some t := t | return none
  unless t.whole do return none
  let some {step := d, all, ..} ← stepRun t.run | throwError "the graph ends before the source, which goes on with {c}"
  unless d == c do throwError "the graph has {d} where the source has {c}"
  return some (t,all)

/-- The run `all` goes on with `p`, after a step that wrote `d` to the return
    buffer or none. -/
def goOn (all : Array Expr) (p e s : Expr) (d : Option Expr := none) : Expr :=
  let ex := match d with
    | none => all[2]!
    | some d => mkApp3 (mkConst ``Extra.mk) d (mkApp (mkConst ``Extra.image) all[2]!) (mkApp (mkConst ``Extra.args) all[2]!)
  mkAppN (evalOf p) #[all[0]!,all[1]!,ex,p,all[3]!,e,s]

/-- `v` of `⟨v,_⟩.val`. -/
partial def value? : Expr → Option Expr
  | .app (.app (.const ``Word256.val _) _) (.app (.app (.app (.const ``Word256.mk _) _) v) _) => some (v.replace value?)
  | _ => none

/-- `j x cd s` as the run `t` of its graph, at the end of an arm. `h` says
    that it is what follows any words like those of `x`. -/
def arrived (h x s t : Expr) : MetaM Expr := do
  let some {all := #[v,cd,ex,k,env,_,p], ..} ← stepRun t true | throwError "an arm of the graph goes on where its source ends"
  let h := mkApp2 h x s
  let .forallE _ _ (.forallE _ same to _) _ ← whnf (← inferType h) | throwError "expected a rule"
  let some (_,left,right) := same.eq? | throwError "expected the words of the join"
  let nat := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [0]) nat
  let cons (x xs : Expr) := mkApp3 (mkConst ``List.cons [0]) nat x xs
  let mut (p,ws,e) := (p,right.appArg!,env)
  let mut all : Array (Expr × Expr × Expr × Expr) := #[]
  repeat
    let .app (.app (.app (.const ``DAG.Flow.alias _) y) j) next := p | break
    let some (_,a,more) := (← whnf ws).app3? ``List.cons | throwError "an arm of the graph names more words than its source"
    all := all.push (y,j,a,e)
    e := mkApp3 (mkConst ``DAG.bindWord) e j (← mkAppM ``HMod.hMod #[(mkApp2 v e y).headBeta,mkConst ``W])
    (p,ws) := (next,more)
  let mut (ys,as,ok,is) := (nil,nil,mkConst ``True.intro,mkConst ``True)
  for (y,j,a,own) in all.reverse do
    ok := mkApp4 (mkConst ``And.intro) (← mkEq (mkApp2 v own y).headBeta a) is (← mkEqRefl a) ok
    (ys,as) := (cons y ys,cons a as)
    is := mkApp5 (mkConst ``DAG.Ends) v own ys j as
  let some (_,r,_) := to.eq? | throwError "expected an equation"
  let mid := left.appArg!.getArg! 0
  return mkAppN (mkConst ``DAG.ended) #[v,cd,ex,k,ys,as,mid,env,s,r,ok,h]

/-- Bytes of the source as the graph has them, and why. The bounds of lengths
    and the list of a loop are among the hypotheses. -/
def bytesProof (views : List (Expr × Expr)) (cd e : Expr) : MetaM (Expr × Expr) := do
  let mut p : Proving := ⟨cd,[],[],views⟩
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``LT.lt 4 then p := {p with small := (t.getArg! 2,d.toExpr)::p.small}
    if let some (_,a,b) := t.eq? then
      if a.isAppOfArity ``List.length 2 && a.appArg!.isFVar then p := {p with lists := (a.appArg!,b,d.toExpr)::p.lists}
  -- Where the bytes are and how many are variables here: the kernel would
  -- work out a word of the calldata to add it up.
  let mut found : Array Expr := #[]
  let mut todo := [e]
  while !todo.isEmpty do
    let t := todo.head!
    todo := todo.tail!
    if let some (off,len) := copy? t then
      for x in [off,len] do unless found.contains x || x.nat?.isSome do found := found.push x
    else todo := t.getAppArgs.toList ++ todo
  let known := p.small.filter fun (x,_) => found.contains x
  let rec named (i : Nat) (xs : Array Expr) : MetaM (Expr × Expr) := do
    if h : i < found.size then
      withLocalDeclD `n (mkConst ``Nat) fun x => named (i+1) (xs.push x)
    else
      let put (e : Expr) := e.replace fun t => (found.idxOf? t).map (xs[·]!)
      let rec bounded (rest : List (Expr × Expr)) (hs : Array Expr) (small : List (Expr × Expr)) : MetaM (Expr × Expr) := do
        match rest with
        | (x,h)::rest => withLocalDeclD `small (put (← inferType h)) fun h' => bounded rest (hs.push h') ((put x,h')::small)
        | [] =>
          let some (to,is) := (← layBytes (some {p with small}) (put e)).2.2.2 | throwError "expected a proof"
          let is := mkAppN (← mkLambdaFVars (xs ++ hs) is) (found ++ (known.map (·.2)).toArray)
          return (to.replaceFVars xs found,is)
      bounded known #[] []
  named 0 #[]

/-- An array that is open, how many elements it has and why, and why the bytes
    are its words. -/
structure Table where
  xs : Expr
  size : Expr
  is : Expr
  len : Expr

/-- A list that a loop writes, while the bytes of the graph lie open. -/
structure Listed where
  ws : Expr
  /-- Its bytes, those of the lists under it, and all of them. -/
  bs : Expr
  us : Expr
  all : Expr := mkApp2 (mkConst ``DAG.topped) bs us
  /-- What follows goes on with it, or is a way out beside one that does. -/
  apart : Bool
  /-- Where the list ends and where it starts, if the loop of the graph carries
      the first or what follows it needs both. -/
  ends : Option (Expr × Expr) := none
  /-- The source accumulates the bytes themselves, with no word-list encoding. -/
  packed : Bool := false
  /-- The table that has these words. -/
  table : Option Table := none
  /-- The bytes of a table as named by the inner loop. -/
  indexed : Option Expr := none

/-- A loop of the graph that writes a list: where that starts, and whether the
    loop carries where it ends. Of two lists the upper one starts after so many
    bytes for each turn and so many words, and `swap` is as in `Link.two`. One
    on a list that is open starts `on` words after the end of that. -/
structure Writes where
  base : Nat
  carries : Bool
  upper : Option (Nat × Nat) := none
  swap : Bool := false
  on : Option Nat := none

/-- The loops that are not linked yet, in order, and the lists that lie open,
    the upper one first. -/
structure Lists where
  nodes : Array Kernel.Node
  part : Name
  loops : IO.Ref (List Writes)
  now : List Listed := []
  /-- The scalar turn for which the stack already has fresh names. -/
  abstracted : Option Expr := none
  /-- Equalities for the unchanged regions of enclosing scalar loops. -/
  frames : List Expr := []

/-- Transport the byte equations of each live region into a child loop. -/
def suspendedLists (suspended : List Listed) (us below : Expr) (skip : Option Nat := none) : MetaM (List Listed) := do
  let lower ← inferType us
  suspended.zipIdx.mapM fun (r,j) => do
    if skip == some j then return r
    let at_ ← withLocalDeclD `a lower fun a => mkLambdaFVars #[a] (mkApp a (mkRawNatLit j))
    let from_ ← mkCongrArg at_ below
    let some was ← (match r.indexed with | some h => pure (some h) | none => bytesOf? r.ws)
      | return r
    let eq ← mkEqTrans from_ was
    let bs := mkApp us (mkRawNatLit j)
    -- These indices live in the proof's unbounded stack. The contract may
    -- have a scoped Add Nat instance implementing modular word addition.
    let all ← if j == 0 then pure us else withLocalDeclD `i (mkConst ``Nat) fun i => do
      mkLambdaFVars #[i] (mkApp us (mkApp2 (mkConst ``Nat.add) i (mkRawNatLit j)))
    let table ← r.table.mapM fun t => do pure {t with is := ← mkEqTrans from_ t.is}
    -- A later write under this suspended region rebuilds the stack from
    -- this tail. It must refer to this loop's parameters at every depth.
    let tail ← withLocalDeclD `i (mkConst ``Nat) fun i => do
      mkLambdaFVars #[i] (mkApp us (mkApp2 (mkConst ``Nat.add) i (mkRawNatLit (j+1))))
    return {r with bs, us := tail, all, table, indexed := some eq}

-- A turn can mention an earlier table state through many paths. Traverse
-- the shared expression once when testing which locals remain live.
def freeIn (e : Expr) : FVarIdSet := (collectFVars {} e).fvarSet

/-- Whether `e` has the list, and not only how many words it has. -/
def Listed.used (l : Listed) (e : Expr) : Bool :=
  let id := l.ws.fvarId!
  let free := freeIn e
  l.table.any (free.contains ·.xs.fvarId!) || free.contains id &&
    (freeIn (e.replace fun t =>
      if t.isAppOfArity ``List.length 2 && t.appArg! == l.ws then some (mkRawNatLit 0)
      else none)).contains id

/-- The lists before `e`. One that nothing uses any more is closed. -/
def Lists.before (l : Lists) (e : Expr) : Lists :=
  let once := Thunk.mk fun _ => unpaired e
  -- Only the exposed prefix can be popped. A dead region below a
  -- live one still occupies its slot in that region's saved stack.
  {l with now := l.now.dropWhile fun x => !(x.apart || x.used e && x.used once.get)}

/-- The lists in the two arms of an `if`, as the exporter has them: one arm
    hands the lists over for the last time. -/
def Lists.arms (l : Lists) (yes no : Expr) : Lists × Lists :=
  let on (b : Bool) := {l with now := l.now.map fun x => {x with apart := x.apart || b}}
  let used (e : Expr) := (l.now.filter (·.used e)).length
  let first := used yes != 0 && used no ≤ used yes
  (on !first,on first)

def Grow.lists : DAG.Grow → List Writes
  | .built _ room none b _ _ p => (if b matches .loop .. then [{base := 0, carries := true, on := some room}] else []) ++ lists b ++ lists p
  | .built _ _ _ b _ _ p | .fork _ b p | .loop _ _ _ b p => lists b ++ lists p
  | .read _ _ p | .look _ _ p | .said _ _ p | .require _ _ p | .write _ _ _ p | .put _ _ p | .under _ _ p | .bytes _ _ _ _ p | .raw _ _ _ p | .part _ _ _ _ p
  | .peek _ _ _ _ _ p | .poke _ _ _ _ _ p | .reply _ _ _ _ p | .take _ _ _ p | .clear _ p => lists p
  | .done _ | .next .. | .leave .. | .relay _ => []

private def packedStart : DAG.Grow → Bool
  | .part _ _ _ _ p | .put _ _ p => match p with
    | .loop .. => true
    | _ => packedStart p
  | _ => false

partial def Flow.lists : DAG.Flow → List Writes
  | .built base _ s _ _ p => (match s with
      | .loop _ _ pace _ _ => [{base,carries := pace matches .bytes _}]
      | .built _ room (some w) (.loop ..) .. => [{base,carries := true,upper := some (w.each,room)}]
      | _ => if packedStart s then [{base,carries := true}] else []) ++ Grow.lists s ++ lists p
  | .choose _ a b | .loop _ a b => lists a ++ lists b
  | .branch _ a b p => lists a ++ lists b ++ lists p
  | .read _ _ p | .write _ _ _ p | .log _ _ p | .require _ _ p | .method p | .arg _ _ p | .closed _ _ _ p
  | .ask _ _ _ p | .look _ _ p | .code _ _ _ p | .create _ _ _ _ p | .reply _ _ p | .alias _ _ p => lists p
  | _ => []

/-- `swaps` is from the arms that the graph was made of. -/
def swapped : List Writes → List Bool → List Writes
  | w::ws,swaps => if w.upper.isSome then {w with swap := swaps.headD false} :: swapped ws swaps.tail else w :: swapped ws swaps
  | [],_ => []

/-- Node `end_` and 32 bytes for each of `n` words after it. -/
def offsetBy (end_ : Expr) (room : Nat) : Expr :=
  if room == 0 then end_ else mkApp2 (mkConst ``wadd) end_ (mkRawNatLit (32*room))

/-- The cursor after a sequence of individual writes. -/
def later (end_ : Expr) (n : Nat) : Expr :=
  (List.range n).foldl (fun x _ => mkApp2 (mkConst ``wadd) x (mkRawNatLit 32)) end_

/-- The first of the words `ys` that a loop carries. -/
def firstWord (ys : Expr) : MetaM Expr :=
  mkAppM ``HMod.hMod #[mkApp3 (mkConst ``List.headD [0]) (mkConst ``Nat) ys (mkRawNatLit 0),mkConst ``W]

/-- The end of a turn whose loop carries where the list ends. -/
private def heapedTurn (l : Listed) (low : Option Listed) (h leads a s : Expr) : MetaM Expr := do
  let two := leads.isAppOf ``Link.Both
  -- After a loop in the turn the list is another one.
  let was := leads.getArg! (if two then 3 else 2)
  let (h,leads) ← if was == l.ws then pure (h,leads) else do
    let some is ← bytesOf? l.ws | throwError "a list of unknown bytes"
    let h ← mkAppM (if two then ``Link.Both.move else ``Link.Leads.move) #[h,is]
    pure (h,← inferType h)
  let given := leads.getAppArgs
  -- The words of a list that its bytes get, why, and where they end.
  let grown (l : Listed) (list : Expr) : MetaM (List Expr × Expr × Expr × Bool) := do
    let some (end_,start) := l.ends | throwError "a turn has no list to add to"
    let (xs,is) ← added l.ws list
    let z := match start with
      | .lit (.natVal n) => mkRawNatLit (n + 32*xs.length)
      | _ => later start xs.length
    return (xs,is.getD (← mkEqRefl list),if is.isSome then later end_ xs.length else z,is.isSome)
  match (if two then low else none) with
  | none =>
    let list := partOf a 1
    let (xs,is,z,on) ← grown l list
    return mkAppN (mkConst (if on then ``Link.Leads.on else ``Link.Leads.anew)) (given ++ #[h,partOf a 0,z,natList xs,s,list,is])
  | some low =>
    let lists := listsOf a 2
    let lists := if given[2]!.isConstOf ``Bool.true then lists.reverse else lists
    let (top,under) := (lists[0]!,lists[1]!)
    let (xs,is,z,on) ← grown l top
    let (zs,is',y,true) ← grown low under | throwError "a turn starts the lower of two lists again"
    return mkAppN (mkConst (if on then ``Link.Both.on else ``Link.Both.anew))
      (given ++ #[h,partOf a 0,z,y,natList xs,natList zs,s,top,under,is,is'])

/-- The end of a turn that adds a word to a list, where the graph adds its
    bytes. -/
def grownTurn (now : List Listed) (e s : Expr) : MetaM Expr := do
  let #[_,next,a] := e.getAppArgs | throwError "expected the end of a turn"
  let carried ← (← getLCtx).findDeclM? fun d => do
    let t ← instantiateMVars d.type
    return if (t.isAppOf ``Link.Both || t.isAppOf ``Link.Leads) && t.appFn!.appArg! == next then some (d.toExpr,t) else none
  if let some (h,leads) := carried then
    let l::low := now | throwError "a turn has no list to add to"
    return ← heapedTurn l low.head? h leads a s
  if let some l := now.head? then
    if l.packed then
      let some (end_,_) := l.ends | throwError "no byte cursor"
      let some (_,xs) := append? (partOf a 1) | throwError "expected a byte append"
      let parts ← fixedParts xs
      let z := parts.foldl (fun z p => mkApp2 (mkConst ``wadd) z (mkRawNatLit p.1)) end_
      let some h ← (← getLCtx).findDeclM? fun d => do
        forallTelescopeReducing d.type fun xs to => do
          let some (_,left,_) := to.eq? | return none
          return if left.getAppFn == next && xs.size == 4 then some d.toExpr else none
        | throwError "expected a byte continuation"
      return mkApp4 h (partOf a 0) z (partOf a 1) s
  let some (h,adds) ← (← getLCtx).findDeclM? fun d => do
      forallTelescopeReducing d.type fun xs to => do
        let some (_,l,_) := to.eq? | return none
        return if l.getAppFn == next then some (d.toExpr,xs.size == 3) else none
    | throwError "expected what a turn leads to"
  let list := partOf a 1
  unless adds do return mkApp2 h (partOf a 0) s
  let some (ws,_) := append? list | throwError "a turn adds one word to the end of its list"
  let ([x],_) ← added ws list | throwError "a turn adds one word to the end of its list"
  return mkApp3 h (partOf a 0) x s

def oldTable : String := "an element of a table was written, and what follows uses the table from before that. Write `t ← Checked.set t i x`"

/-- Project a child loop's stack equalities back to a suspended region.
    Only transport through actual equalities, never through a write. -/
private def restoreStack (us orig : Expr) : MetaM (Option Expr) := do
  if ← isDefEqGuarded us orig then return some (← mkEqRefl us)
  let mut tail := us
  let mut eq ← mkEqRefl tail
  for decl in (← getLCtx).decls.toArray.reverse do
    let some d := decl | continue
    let some (_,l,r) := d.type.eq? | continue
    unless l.isFVar && tail.containsFVar l.fvarId! && !r.containsFVar l.fvarId! do continue
    let f ← mkLambdaFVars #[l] tail
    eq ← mkEqTrans eq (← mkCongrArg f d.toExpr)
    tail := f.beta #[r]
    if ← isDefEqGuarded tail orig then
      return some eq
  return none

/-- A scalar loop between a table write and its continuation gives the
    unchanged regions fresh parameters. Transport the saved stack, keeping
    the new bytes of the write and the values of earlier reads intact. -/
private def resumeTable (frames : List Expr) (proof : Expr) : MetaM Expr := do
  let mut h := proof
  for same in frames.reverse do
    let some (_,_,old) := (← inferType same).eq? | continue
    let rhs := (← inferType h).appArg!
    let #[_,top,tail,s] := rhs.getAppArgs | continue
    let change ← withLocalDeclD `v (← inferType old) fun v => do
      let (front,back) := if top == old then (v,tail)
        else if tail.isAppOfArity ``DAG.setRegion 3 && tail.getArg! 0 == old then
          (top,mkApp3 tail.getAppFn v (tail.getArg! 1) tail.appArg!)
        else (top,tail)
      if front == top && back == tail then return none
      let k := rhs.appFn!.appFn!.appFn!
      return some (← mkLambdaFVars #[v] (mkApp3 k front back s))
    if let some k := change then
      h ← mkEqTrans h (← mkCongrArg k (← mkEqSymm same))
  return h

/-- The end of a turn that goes on with its table. -/
def tableTurn (lists : Lists) (e s : Expr) : MetaM Expr := do
  let now := lists.now
  let #[_,next,a] := e.getAppArgs | throwError "expected the end of a turn"
  if pairOfTables (e.getArg! 0).appArg! then
    let some h ← (← getLCtx).findDeclM? fun d => do
        let type ← instantiateMVars d.type
        return if type.isAppOf ``Link.KeptBoth && type.appFn!.appArg! == next then some d.toExpr else none
      | throwError "expected the continuation of a two-table loop"
    let pair := partOf a 1
    let current (x : Expr) : MetaM (Expr × Table) := do
      let some {bs,table := some t,..} := now.find? (fun r => r.table.any (·.xs == x)) | throwError oldTable
      return (bs,t)
    let (bs,t) ← current (partOf pair 0)
    let (ts,u) ← current (partOf pair 1)
    return ← resumeTable lists.frames (mkAppN h #[partOf a 0,t.xs,u.xs,bs,ts,s,t.is,t.len,u.is,u.len])
  let some (h,grows) ← (← getLCtx).findDeclM? fun d => do
      let type ← instantiateMVars d.type
      return if (type.isAppOf ``Link.Kept || type.isAppOf ``Link.KeptBelow || type.isAppOf ``Link.Pushed) && type.appFn!.appArg! == next then
        some (d.toExpr,type.isAppOf ``Link.Pushed) else none
    | throwError "expected what a turn leads to"
  let list := partOf a 1
  let (xs,more) := if grows && list.isAppOfArity ``Array.push 3 then ((list.getArg! 1).consumeMData,#[list.appArg!]) else (list,#[])
  let some {bs, us, table := some t, ..} := now.find? (fun r => r.table.any (·.xs == xs)) | throwError oldTable
  let proof := mkAppN h (#[partOf a 0,xs,bs] ++ more ++ #[s,t.is,t.len])
  let kind ← inferType h
  if kind.isAppOf ``Link.KeptBelow then return ← resumeTable lists.frames proof
  unless kind.isAppOf ``Link.Kept do return proof
  let orig := kind.getArg! 3
  if us == orig then return proof
  if let some eq ← restoreStack us orig then
    let body := (← inferType proof).appArg!
    let resume ← withLocalDeclD `stack (← inferType us) fun v =>
      mkLambdaFVars #[v] (mkApp2 body.appFn!.appFn! v s)
    return ← mkEqTrans proof (← mkCongrArg resume (← mkEqSymm eq))
  return proof

/-- The end of a turn that leaves the lists alone while they lie open. -/
def besideTurn? (now : List Listed) (e s : Expr) : MetaM (Option Expr) := do
  let #[_,next,a] := e.getAppArgs | return none
  (← getLCtx).findDeclM? fun d => do
    let .forallE _ _ (.forallE _ _ to _) _ ← instantiateMVars d.type | return none
    let some (_,l,r) := to.eq? | return none
    unless l == mkApp2 next (.bvar 1) (.bvar 0) do return none
    let proof := mkApp2 d.toExpr a s
    if let some {bs, us, table := some _, ..} := now.head? then
      unless r.getAppArgs.contains bs do
        let body := (← inferType proof).appArg!
        let #[_,orig,tail,_] := body.getAppArgs | throwError oldTable
        let some front ← restoreStack bs orig | throwError oldTable
        let some back ← restoreStack us tail | throwError oldTable
        let head ← mkCongrArg body.appFn!.appFn!.appFn! front
        let stack ← mkCongr head back
        return some (← mkEqTrans proof (← mkEqSymm (← mkCongrFun stack s)))
    return some proof

/-- What a linked end says without the list `ws` of the source. The bound of a
    word may still name it, as a proof does not say what it is about. -/
def lacks (ws to : Expr) (what : String) : MetaM Expr := do
  unless (freeIn to).contains ws.fvarId! do return to
  let bare := to.replaceFVar ws (natList [])
  unless ← isDefEq to bare do throwError what
  return bare
def withoutTable (xs to : Expr) : MetaM Expr := do
  unless (freeIn to).contains xs.fvarId! do return to
  let bare := to.replaceFVar xs (mkApp (mkConst ``Array.empty [0]) (mkConst ``U256))
  unless ← isDefEq to bare do throwError "a table is read and written by index, and handed over as `encoded [.ofWords (t.toList.map (·.val))]` or its words"
  return bare
def without (ws h : Expr) (what : String) : MetaM Expr := do
  lacks ws (unpaired (← inferType h).appArg!.headBeta) what

end Tarn.Read
