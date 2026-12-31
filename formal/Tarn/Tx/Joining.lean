/- Where paths of a source meet, found before it is read. `do` names what
   follows an `if`, and a helper's `if` comes before the rest of its caller.
   Both become `Link.joined`, or are repeated in each arm as before. Every
   step has a proof, and the reader checks the whole. No syntax here. -/
import Lean
import Tarn.Tx.Join
import Tarn.Tx.ProbeLift

namespace Tarn.Tx.Joining
open Lean Meta Surface

/-- Ways to end in a revert, or for good. What is bound after one is gone. -/
def ends (e : Expr) : Bool :=
  [``throw,``MonadExceptOf.throw,``Link.abort,``Tx.relay,``Tx.bubble,``Tx.destroy,``deploy].any e.isAppOf

/-- The parts of an action that runs one of its arguments last. -/
private inductive Tail where
  | bind (a f : Expr)
  | fork (yes no : Expr)
  | join (k b : Expr)
  | none

private def tailOf (e : Expr) : Tail :=
  if e.isAppOfArity ``Bind.bind 6 then .bind (e.getArg! 4) e.appArg!
  else if e.isAppOfArity ``_root_.ite 5 then .fork (e.getArg! 3) e.appArg!
  else if e.isAppOfArity ``Link.joined 4 then .join (e.getArg! 2) e.appArg!
  else .none

/-- Whether a way through `e` goes on. -/
partial def lives (e : Expr) : Bool :=
  match e.consumeMData with
  | .lam _ _ b _ | .letE _ _ _ b _ => lives b
  | e => match tailOf e with
    | .bind a f => lives a && lives f
    | .fork a b => lives a || lives b
    | .join k b => lives k && lives b
    | .none => !ends e

/-- An `if` with two sides that go on, or paths that meet already. -/
def forks (e : Expr) : Bool :=
  let e := e.consumeMData
  match tailOf e with
  | .fork a b => lives a && lives b
  | .join .. => lives e
  | _ => false

/-- How often `e` goes on by the bound variable `i`, or by `x`. -/
partial def uses (e : Expr) (i : Nat) (x : Option Expr := none) : Nat :=
  let own (e : Expr) : Bool := match x with
    | some x => e.containsFVar x.fvarId!
    | none => e.hasLooseBVar i
  match e.consumeMData with
  | .lam _ _ b _ => uses b (i+1) x
  | .letE _ _ v b _ => (if own v then 2 else 0) + uses b (i+1) x
  | e =>
    if !own e then 0 else match tailOf e with
    | .bind a f => (if own a then 2 else 0) + if lives a then uses f i x else 0
    | .fork a b => uses a i x + uses b i x
    | .join k b => uses k i x + uses b i x
    | .none =>
      if e.isAppOfArity ``Link.asked 3 || e.isAppOfArity ``Link.made 4 then uses e.appArg! i x
      else 1

/-- The size of what runs after a point and, with every join written out,
    what it would be. `names` are the sizes of what the bound variables lead
    to. -/
private partial def sizes (names : List Nat) (e : Expr) : Nat × Nat :=
  let add (a b : Nat × Nat) := (a.1+b.1,a.2+b.2)
  match e.consumeMData with
  | .lam _ _ b _ | .letE _ _ _ b _ => sizes (0::names) b
  | e => match tailOf e with
    | .bind _ f => add (1,1) (sizes names f)
    | .fork a b => add (1,1) (add (sizes names a) (sizes names b))
    | .join k b =>
      let k := sizes names k
      match b.consumeMData with
      | .lam _ _ b _ => let b := sizes (k.2::names) b; (k.1+b.1,b.2)
      | _ => k
    | .none =>
      if let .bvar i := e.getAppFn then (0,names.getD i 0)
      else if e.isAppOf ``Link.leave || e.isAppOf ``Link.settle || e.isAppOf ``Link.ended || e.getAppFn.isFVar then (0,0)
      else if e.isAppOfArity ``Link.asked 3 || e.isAppOfArity ``Link.made 4 then add (1,1) (sizes names e.appArg!)
      else if e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5 then add (1,1) (add (sizes names (e.getArg! 3)) (sizes names e.appArg!))
      else if e.isLambda then sizes names e else (1,1)

/-- How many steps a source without its joins has more. -/
def copied (e : Expr) : Nat := let (own,all) := sizes [] e; all - own

/-- Too little to be worth two jumps. -/
private def slight (k : Expr) : Bool := (sizes [] k).2 ≤ 1

/-- Whether a loop or a join can carry a value of this type as words. -/
partial def carried (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isAppOfArity ``Prod 2 then return (← carried (type.getArg! 0)) && (← carried type.appArg!)
  return type.isAppOf ``PUnit || type.isConstOf ``Address || type.isConstOf ``Bool || type.isAppOfArity ``IntN 1 ||
    type.isAppOfArity ``Word256 1

private def isTx (type : Expr) : MetaM Bool := return (← whnfR type).isAppOfArity ``Tx 1

def isEntry (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  return type.isAppOfArity ``Tx 1 && type.appArg!.isAppOfArity ``List 1 && type.appArg!.appArg!.isConstOf ``Nat

/-- `let next := fun x y .. => rest; arms`, if more than one way leads to
    `next`. What it takes becomes one value, without the units. simp takes a
    row of lets at once, so values before `next` are filled in here. -/
partial def named (e : Expr) : MetaM (Option Expr) := do
  let .letE name type k arms _ := e | return none
  if let some e ← found name type k arms then return some e
  named (arms.instantiate1 k).headBeta
where found (name : Name) (type k arms : Expr) : MetaM (Option Expr) := do
  unless type.isForall && uses arms 0 ≥ 2 do return none
  forallTelescope type fun xs to => do
    unless ← isTx to do return none
    let types ← xs.mapM (inferType ·)
    unless ← types.allM fun t => return !t.hasAnyFVar (xs.contains <| .fvar ·) && (← carried t) do return none
    if to.hasAnyFVar (xs.contains <| .fvar ·) then return none
    let kept ← (xs.zip types).filterM fun (_,t) => return !(← whnfR t).isAppOf ``PUnit
    let unit := mkConst ``PUnit.unit [1]
    let (from_,all) ← match kept.toList.reverse with
      | [] => pure (mkConst ``PUnit [1],unit)
      | (x,t)::more => more.foldlM (init := (t,x)) fun (type,v) (x,t) => return (← mkAppM ``Prod #[t,type],← mkAppM ``Prod.mk #[x,v])
    let k ← withLocalDeclD `a from_ fun a => do
      let mut part := a
      let mut args := xs
      for x in xs, i in [0:xs.size] do
        let some n := kept.findIdx? (·.1 == x) | args := args.set! i unit
        if n + 1 == kept.size then args := args.set! i part
        else
          args := args.set! i (← mkAppM ``Prod.fst #[part])
          part ← mkAppM ``Prod.snd #[part]
      mkLambdaFVars #[a] (k.beta args)
    let b ← withLocalDeclD name (.forallE `a from_ to .default) fun j => do
      mkLambdaFVars #[j] (arms.instantiate1 (← mkLambdaFVars xs (.app j all))).headBeta
    return some (mkApp4 (mkConst ``Link.joined) from_ to k b)

-- The lemmas that Lean adds for it would rest on `Classical.choice`.
set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- What the ends of an action become: `k`, and what each name leads to. -/
private structure Ways where
  k : Expr
  after : Expr → MetaM (Expr × Expr)
  names : List (Expr × Expr × Expr) := []

/-- `e >>= k` with `k` at the end of each way through `e`, and why. -/
private partial def spread (w : Ways) (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData
  let onEach (f : Expr) : MetaM (Expr × Expr) := do
    let .forallE n d _ _ ← whnfR (← inferType f) | throwError "expected a function, not {f}"
    withLocalDeclD n d fun x => do
      let (b,h) ← spread w (f.beta #[x])
      return (← mkLambdaFVars #[x] b,← mkLambdaFVars #[x] h)
  if let some (_,to,is) := w.names.find? (·.1 == e.getAppFn) then
    if e.getAppNumArgs == 1 then return (.app to e.appArg!,.app is e.appArg!)
  match tailOf e with
  | .bind a f =>
    let (g,h) ← onEach f
    return (← mkAppM ``Bind.bind #[a,g],← mkAppOptM ``Link.bind_to #[none,none,none,a,f,w.k,g,h])
  | .fork a b =>
    let p := e.getArg! 1
    -- simp rewrites a test and leaves the instance of the old one.
    let want := mkApp (mkConst ``Decidable) p
    let i ← if (← instantiateMVars (← inferType (e.getArg! 2))) == want then pure (e.getArg! 2)
      else pure <| (← synthInstance? want).getD (e.getArg! 2)
    let (x,hx) ← spread w a
    let (y,hy) ← spread w b
    -- Lean may infer the short name of the type, by which the reader knows no `if`.
    let to ← whnfR (← inferType x)
    return (← mkAppOptM ``_root_.ite #[to,p,i,x,y],← mkAppOptM ``Link.split_to #[none,none,p,e.getArg! 2,i,a,b,w.k,x,y,hx,hy])
  | .join a b =>
    let (a',ha) ← onEach a
    let .forallE n s _ _ ← whnfR (← inferType a) | throwError "expected a function, not {a}"
    let .lam _ _ body _ := b.consumeMData | throwError "a join names what follows"
    let old ← inferType a
    let new ← inferType a'
    let (b',hb) ← withLocalDeclD `j old fun j => withLocalDeclD `j' new fun j' => do
      let is ← withLocalDeclD n s fun x => do
        mkForallFVars #[x] (← mkEq (← mkAppM ``Bind.bind #[.app j x,w.k]) (.app j' x))
      withLocalDeclD `is is fun h => do
        let (b',hb) ← spread {w with names := (j,j',h)::w.names} (body.instantiate1 j)
        if b'.containsFVar j.fvarId! then throwError "a path that meets others is used other than at an end"
        return (← mkLambdaFVars #[j'] b',← mkLambdaFVars #[j,j',h] hb)
    return (← mkAppM ``Link.joined #[a',b'],← mkAppOptM ``Link.joined_to #[none,none,none,a,b,w.k,a',b',ha,hb])
  | .none =>
    if e.isAppOfArity ``Pure.pure 4 then
      let (b,h) ← w.after e.appArg!
      return (b,← mkAppOptM ``Link.pure_to #[none,none,e.appArg!,w.k,b,h])
    let .forallE n d _ _ ← whnfR (← inferType w.k) | throwError "expected a function, not {w.k}"
    let (g,h) ← withLocalDeclD n d fun x => do
      let (b,h) ← w.after x
      return (← mkLambdaFVars #[x] b,← mkLambdaFVars #[x] h)
    return (← mkAppM ``Bind.bind #[e,g],← mkAppOptM ``Link.last_to #[none,none,e,w.k,g,h])

/-- The number `a` as a word, where it is a literal below 2^256 or the value of
    a word already. -/
private def asWord (a : Expr) : MetaM (Option Expr) := do
  let a ← instantiateMVars a.consumeMData
  let word := mkConst ``Domain.uint
  if a.isAppOfArity ``Word256.val 2 then
    return some (mkApp3 (mkConst ``Word256.mk) word a (mkApp2 (mkConst ``Word256.bound) (a.getArg! 0) a.appArg!))
  let some n := a.nat? <|> a.rawNatLit? | return none
  unless n < 2^256 do return none
  let bound := (← inferType (mkApp (mkConst ``Word256.mk) word)).bindingBody!.bindingDomain!
  return some (mkApp3 (mkConst ``Word256.mk) word a (← mkDecideProof (bound.instantiate1 a)))

/-- `spreads` for a `Nat`. The ends that `asWord` knows lead to the join, and
    each of the others runs what follows on its own. -/
private def spreadsNat (x k r : Expr) : MetaM (Expr × Expr) := do
  let u := mkApp (mkConst ``Word256) (mkConst ``Domain.uint)
  let by_ ← withLocalDeclD `w u fun w => do
    mkLambdaFVars #[w] (k.beta #[mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) w])
  withLocalDeclD `j (.forallE `w u r .default) fun j => do
    let is ← withLocalDeclD `w u fun w => do
      mkForallFVars #[w] (← mkEq (.app k (mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) w)) (.app j w))
    withLocalDeclD `is is fun h => do
      let after (a : Expr) : MetaM (Expr × Expr) := do
        let some w ← asWord a | return (k.beta #[a],← mkEqRefl (k.beta #[a]))
        return (.app j w,← mkExpectedTypeHint (.app h w) (← mkEq (.app k a) (.app j w)))
      let (b,hb) ← spread {k,after} x
      let arms ← mkLambdaFVars #[j] b
      let h ← mkLambdaFVars #[j,h] hb
      return (← mkAppM ``Link.joined #[by_,arms],← mkAppOptM ``Link.shared_word #[none,x,k,arms,h])

/-- `e >>= k` in an entry, where paths through `e` meet. -/
def spreads (e : Expr) : MetaM (Option (Expr × Expr)) := withDefault do
  unless e.isAppOfArity ``Bind.bind 6 && forks (e.getArg! 4) do return none
  unless ← isEntry (← inferType e) do return none
  let (x,k) := ((e.getArg! 4).consumeMData,e.appArg!)
  let .forallE _ d r _ ← whnfR (← inferType k) | return none
  if !slight k && (← whnfR d).isConstOf ``Nat then return some (← spreadsNat x k r)
  if slight k || !(← carried d) then
    if x.isAppOf ``_root_.ite then return none
    return some (← spread {k,after := fun a => return (k.beta #[a],← mkEqRefl (k.beta #[a]))} x)
  withLocalDeclD `j (.forallE `x d r .default) fun j => do
    let is ← withLocalDeclD `x d fun x => do mkForallFVars #[x] (← mkEq (.app k x) (.app j x))
    withLocalDeclD `is is fun h => do
      let (b,hb) ← spread {k,after := fun a => return (.app j a,.app h a)} x
      let arms ← mkLambdaFVars #[j] b
      let h ← mkLambdaFVars #[j,h] hb
      return some (← mkAppM ``Link.joined #[k,arms],← mkAppOptM ``Link.shared #[none,none,x,k,arms,h])

/-- Another end than those of `j`: the next turn of a loop around it, or what
    follows another join. An arm of `Flow.branch` has no way there. -/
private def strays (j e : Expr) : MetaM Bool := do
  (collectFVars {} e).fvarIds.anyM fun x => do
    if x == j.fvarId! then return false
    let .forallE _ _ to _ ← whnfR (← x.getType) | return false
    return (← isEntry to) || (← whnfR to).isForall

/-- Calls which replace the last reply, in a branch or a loop body. -/
def replies (e : Expr) : Bool :=
  (e.find? fun x => [``Link.asked, ``Link.made, ``Link.probe, ``Tx.recover, ``Tx.precompile,
    ``Tx.precompileSlice, ``Tx.precompileReply, ``Tx.precompileSliceReply].any x.isAppOf).isSome

/-- A join in an entry: right at the `if` whose sides both lead there, or
    gone. `lane` says how to carry another type than U256. -/
def settles (lane : Expr → MetaM (Option Expr)) (e : Expr) : MetaM (Option (Expr × Option Expr)) := do
  unless e.isAppOfArity ``Link.joined 4 do return none
  unless ← isEntry (e.getArg! 1) do return none
  let (from_,k,b) := (e.getArg! 0,e.getArg! 2,e.appArg!)
  let gone := some ((b.beta #[k]),none)
  let .lam name type body _ := b.consumeMData | return none
  if uses body 0 < 2 || slight k || !(← carried from_) then return gone
  if let some l ← lane from_ then
    let h ← mkAppOptM ``Link.joined_put #[none,none,none,l,k,b]
    let some (_,_,to) := (← inferType h).eq? | throwError "expected an equation"
    return some (to.headBeta,some h)
  withLocalDeclD name type fun j => do
    let body := (body.instantiate1 j).consumeMData
    let again (b : Expr) : MetaM Expr := return mkApp4 (mkConst ``Link.joined) from_ (e.getArg! 1) k (← mkLambdaFVars #[j] b)
    let within (f : Expr) : MetaM Expr := lambdaTelescope f fun xs b => do mkLambdaFVars xs (← again b)
    let has (e : Expr) := e.containsFVar j.fvarId!
    let last (f : Expr) : MetaM (Option (Expr × Option Expr)) := do
      if has body.appFn! || !f.isLambda then return gone
      return some (.app body.appFn! (← within f),none)
    match tailOf body with
    | .bind _ f => last f
    | .fork a b =>
      let (p,q) := (has a,has b)
      if has body.appFn!.appFn! then return gone
      if p && q then
        if (← strays j a) || (← strays j b) then return gone
        -- The reply that `k` reads must still be the last one.
        let read := (← (collectFVars {} k).fvarIds.anyM fun x => return (← whnfR (← x.getType)).isAppOf ``List)
        if read && (replies a || replies b) then return gone
        return none
      return some (mkAppN body.getAppFn ((body.getAppArgs.set! 3 (← if p then again a else pure a)).set! 4 (← if q then again b else pure b)),none)
    | .join a b =>
      if has b || !a.isLambda then return gone
      return some (mkAppN body.getAppFn (body.getAppArgs.set! 2 (← within a)),none)
    | .none =>
      if body.isAppOfArity ``Link.asked 3 || body.isAppOfArity ``Link.made 4 || body.isAppOfArity ``Link.loop 5 ||
          body.isAppOfArity ``Link.filled 5 then
        last body.appArg!
      else return gone

end Tarn.Tx.Joining
