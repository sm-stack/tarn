import Tarn.Tx.Reader.Rules
import Tarn.Tx.Reader.Staged

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-- Both constructors and methods pass custom errors to `Link.abort_req`. -/
private theorem errorWords (s : Nat) (args : List Nat) : errorPayload s args = callData s args := by
  rw [errorPayload,callData,Kernel.flatMap_wordBytes]
  congr 1
  simp [selectorBytes,bytesOf,bytesRev,Nat.div_div_eq_div_mul]

/-- The bytes of an `Error(string)` with a written text are a selector and
    words, as those of an `error!` are. -/
private def message (e : Expr) : MetaM (Option Simp.Result) := do
  -- A literal byte update may change the selector, the ABI length or padding.
  -- Preserve every byte and let the kernel compare the two encodings.
  if e.isAppOfArity ``List.set 4 && (e.getArg! 1).isAppOf ``callData &&
      !e.hasFVar && !e.hasMVar && !e.hasLooseBVars then
    let bytes := (← entries e).toList.map fun x => x.rawNatLit?.getD 256
    unless bytes.length % 32 == 4 && bytes.all (· < 256) do return none
    let word (xs : List Nat) := xs.foldl (256 * · + ·) 0
    let ws := (List.range (bytes.length / 32)).map fun i => mkNatLit (word ((bytes.drop (4+32*i)).take 32))
    let to := mkApp2 (mkConst ``callData) (mkNatLit (word (bytes.take 4))) (← mkListLit (mkConst ``Nat) ws)
    return some {expr := to,proof? := some (mkExpectedPropHint (← mkEqRefl to) (← mkEq e to))}
  unless e.isAppOfArity ``Surface.stringPayload 1 do return none
  let .lit (.strVal text) := e.appArg!.consumeMData | throwError "the text of Error(string) is a literal, not {e.appArg!}"
  let bytes := text.toUTF8.toList.map UInt8.toNat
  let rec words (n : Nat) (bs : List Nat) : List Nat := match n with
    | 0 => []
    | n+1 => ((bs.take 32) ++ List.replicate (32 - bs.length) 0).foldl (256 * · + ·) 0 :: words n (bs.drop 32)
  let ws := [32,bytes.length] ++ words ((bytes.length + 31) / 32) bytes
  let to := mkApp2 (mkConst ``callData) (mkNatLit 0x08c379a0) (← mkListLit (mkConst ``Nat) (ws.map mkNatLit))
  -- For the kernel alone, which adds up the bytes of both.
  return some {expr := to, proof? := some (mkExpectedPropHint (← mkEqRefl to) (← mkEq e to))}
/-- That the word `v` fits, from what it is made of. -/
private partial def fits? (v : Expr) : Option Expr := do
  let v := v.consumeMData
  let .const f _ := v.getAppFn | none
  let both := [(``wadd,``Link.add_lt),(``wsub,``Link.sub_lt),(``wmul,``Link.mul_lt),(``sdivW,``Kernel.sdivW_lt),
    (``smodW,``Kernel.smodW_lt),(``weq,``Link.eq_lt),(``wlt,``Link.lt_lt),(``sltW,``Link.slt_lt)]
  match f,v.getAppArgs with
  | ``Word256.val,#[d,x] => return mkApp2 (mkConst ``Word256.bound) d x
  | ``wand,#[x,y] => return mkApp3 (mkConst ``andBound) x y (← fits? y)
  | ``wor,#[x,y] => return mkApp4 (mkConst ``orBound) x y (← fits? x) (← fits? y)
  | ``decision,#[c,x,y] => return mkApp5 (mkConst ``chooseBound) c x y (← fits? x) (← fits? y)
  | ``wshr,#[s,x] => return mkApp3 (mkConst ``shr_small) s x (← fits? x)
  | ``wbyte,#[s,x] => return mkApp2 (mkConst ``byte_small) s x
  | ``wiszero,#[x] => return mkApp (mkConst ``Link.zero_lt) x
  | ``wxor,#[x,y] => return mkApp4 (mkConst ``Link.xor_lt) x y (← fits? x) (← fits? y)
  | ``sarW,#[s,x] =>
    if x.isAppOfArity ``wshl 2 then return mkApp3 (mkConst ``Link.sar_lt) s x.appFn!.appArg! x.appArg! else none
  | _,#[x,y] => return mkApp2 (mkConst (← both.lookup f)) x y
  | _,_ => none

/-- The same, or that it is a small number or a word that `Word256.ofNat` cut. -/
private partial def bounded? (v : Expr) : MetaM (Option Expr) := do
  if let some h := fits? v then return some h
  -- A wrapping expression may still use the surface operator instance.
  if [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HMod.hMod,``wmod,``wmulmod].any v.isAppOf then
    if let some h ← observing? (FromPure.wordBound v) then return some h
  let below := mkConst ``W
  if v.isAppOfArity ``wand 2 then
    let some h ← bounded? v.appArg! | return none
    return some (mkApp3 (mkConst ``andBound) (v.getArg! 0) v.appArg! h)
  if v.hasFVar || v.hasMVar then return none
  let some n ← evalNat (← whnfR v) | return none
  if 2^256 ≤ n then return none
  return some (← mkDecideProof (← mkLt v below))

/-- Only the positive arm can use the equality to specialize its calls. -/
private theorem atLiteral {α : Type} (x n : Nat) (d : Decidable (x = n)) (f : Nat → α) (b : α) :
    @_root_.ite α (x = n) d (f x) b = @_root_.ite α (x = n) d (f n) b := by
  by_cases h : x = n
  · rw [ite_eq_left h, ite_eq_left h, h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Decide a closed action before simp descends into either branch. Use
    the original instance and its evidence, leaving open or costly tests
    to the ordinary branch rules. Held arguments are still parameters. -/
private def closedAction (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``_root_.ite 5 do return none
  let #[ty,c,d,yes,no] := e.getAppArgs | return none
  unless [``Tx,``View,``Surface.Pure,``Surface.StdDo.Action,``Link.Entry].any ty.isAppOf do return none
  -- Close arithmetic with a literal operand before opening a helper.
  -- Leave bare arguments and loop tests symbolic so the continuation
  -- retains the same carried words as the other arm.
  if c.isAppOfArity ``Eq 3 && (c.getArg! 0).isConstOf ``Nat then
    let x := (c.getArg! 1).consumeMData
    let n := c.appArg!.consumeMData
    let literal (t : Expr) := (t.nat? <|> t.rawNatLit?).isSome
    if x.isFVar && literal n && !n.hasFVar && !n.hasMVar && !n.hasLooseBVars && yes.containsFVar x.fvarId! then
      return ← withLocalDeclD `operand (mkConst ``Nat) fun v => do
        let body := yes.replace fun t => do
          if !t.hasFVar then return t
          unless [``wadd,``wsub,``wmul].any (t.isAppOfArity · 2) ||
              [``HAdd.hAdd,``HSub.hSub,``HMul.hMul].any (t.isAppOfArity · 6) do failure
          let .app (.app op a) b := t | none
          if a.consumeMData == x && literal b.consumeMData then return mkApp2 op v b
          if b.consumeMData == x && literal a.consumeMData then return mkApp2 op a v
          none
        if body == yes then return none
        let f ← mkLambdaFVars #[v] body
        let h := mkApp6 (mkConst ``atLiteral) ty x n d f no
        -- A dependent field may still prove a bound on the original operand.
        unless ← tryCatchRuntimeEx (withCurrHeartbeats <|
          withTheReader Core.Context ({· with maxHeartbeats := 50000}) (isTypeCorrect h))
          (fun _ => pure false) do return none
        return some {expr := mkApp2 e.appFn!.appFn! (f.beta #[n]) no, proof? := some h}
  if c.hasFVar || c.hasMVar || c.hasLooseBVars || d.hasFVar || d.hasMVar || d.hasLooseBVars then
    return none
  let reduce : MetaM (Option Expr) := do
    c.forEach fun t => do
      Core.checkSystem "closed action"
      if t.isConstOf ``Link.held then failure
    return some (← withTransparency .all <| whnf (mkApp2 (mkConst ``Decidable.decide) c d))
  let some v ← tryCatchRuntimeEx (withCurrHeartbeats <|
    withTheReader Core.Context ({· with maxHeartbeats := 50000}) reduce) (fun _ => pure none)
    | return none
  let (rule,evidence,arm) ← if v.isConstOf ``true then pure (``if_pos,``of_decide_eq_true,yes)
    else if v.isConstOf ``false then pure (``if_neg,``of_decide_eq_false,no)
    else return none
  let hc := mkApp3 (mkConst evidence) c d (← mkEqRefl v)
  let h := mkApp6 (mkConst rule e.getAppFn.constLevels!) c d hc ty yes no
  return some {expr := arm, proof? := some h}

private def chosen (lifted : Bool) (e : Expr) : MetaM (Option Simp.Result) := do
  if e.isAppOfArity ``Min.min 4 && (e.getArg! 0).isConstOf ``Nat then
    let x := e.getArg! 2
    let y := e.appArg!
    let some (rule,h) ← (do
      if let some h ← bounded? y then return some (``min_right,h)
      if let some h ← bounded? x then return some (``min_left,h)
      return none) | return none
    let proof := mkApp3 (mkConst rule) x y h
    let some (_,_,to) := (← inferType proof).eq? | return none
    return some {expr := to,proof? := some proof}
  unless e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isConstOf ``Nat do return none
  let easy (x : Expr) := !x.hasFVar || x.isAppOf ``Word256.val || x.isFVar
  -- A pair of literals is cheaper as one mask. A computed operand can
  -- instead be left in its own arm, sharing the test with other words.
  -- The lifted word loop encoder sees the selection before grouping.
  -- Use its original Boolean flag directly when both bounds are available.
  let proof ← if lifted || (easy (e.getArg! 3) && easy e.appArg!) then do
      let some hm ← bounded? (e.getArg! 3) | return none
      let some hn ← bounded? e.appArg! | return none
      pure (mkAppN (mkConst ``Link.nat_ite) #[e.getArg! 1,e.getArg! 2,e.getArg! 3,e.getArg! 4,hm,hn])
    else pure (mkAppN (mkConst ``chooseIf) #[e.getArg! 1,e.getArg! 2,e.getArg! 3,e.getArg! 4])
  let some (_,_,to) := (← inferType proof).eq? | return none
  return some {expr := to,proof? := some proof}

private partial def flagPicks (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let b := b.consumeMData
  if b.isAppOfArity ``_root_.ite 5 then
    let h := mkAppN (mkConst ``chooseBool) #[b.getArg! 1,b.getArg! 2,b.getArg! 3,b.appArg!]
    let some (_,_,to) := (← inferType h).eq? | return none
    return some (to,h)
  if b.isAppOfArity ``Bool.not 1 then
    let some (a,h) ← flagPicks b.appArg! | return none
    return some (.app b.appFn! a,← mkCongrArg b.appFn! h)
  unless b.isAppOfArity ``Bool.or 2 || b.isAppOfArity ``Bool.and 2 do return none
  let (x,y) := (b.getArg! 0,b.appArg!)
  match ← flagPicks x,← flagPicks y with
  | none,none => return none
  | some (x,h),none => return some (mkApp2 b.getAppFn x y,← mkCongrFun (← mkCongrArg b.getAppFn h) y)
  | none,some (y,h) => return some (mkApp2 b.getAppFn x y,← mkCongrArg b.appFn! h)
  | some (x,h),some (y,g) => return some (mkApp2 b.getAppFn x y,← mkCongr (← mkCongrArg b.getAppFn h) g)

/-- A test of flags as one of words. `b = true` stays, which is how an `if`
    asks for the flag `b`, and the other tests with a constant become it. -/
private def flagTests (e : Expr) : MetaM (Option Simp.Result) := do
  let by_ (h : Expr) : MetaM (Option Simp.Result) := do
    let some (_,_,to) := (← inferType h).eq? | return none
    return some {expr := to,proof? := some h}
  let bool := mkConst ``Bool
  if e.isAppOfArity ``Eq 3 && e.getArg! 0 == bool then
    let (a,b) := (e.getArg! 1,e.appArg!)
    if b.isConstOf ``Bool.true then
      -- An `if` alone has its rule, `Link.flag_if`.
      if a.isAppOf ``_root_.ite then return none
      let some (a,h) ← flagPicks a | return none
      return some {expr := .app (.app e.appFn!.appFn! a) b,proof? := some (← mkCongrFun (← mkCongrArg e.appFn!.appFn! h) b)}
    if a.isConstOf ``Bool.true then return ← by_ (mkApp (mkConst ``Link.on_flag) b)
    if b.isConstOf ``Bool.false then return ← by_ (mkApp (mkConst ``Link.flag_off) a)
    if a.isConstOf ``Bool.false then return ← by_ (mkApp (mkConst ``Link.off_flag) b)
    return ← by_ (mkApp2 (mkConst ``Link.flag_same) a b)
  if e.isAppOfArity ``Ne 3 && e.getArg! 0 == bool then return ← by_ (mkApp2 (mkConst ``Link.flag_apart) (e.getArg! 1) e.appArg!)
  if e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isProp then
    let decided (p : Expr) : MetaM (Option Expr) := return (← synthInstance? (mkApp (mkConst ``Decidable) p))
    let (a,b) := (e.getArg! 3,e.appArg!)
    let some i ← decided a | return none
    let some j ← decided b | return none
    return ← by_ (mkAppN (mkConst ``Link.test_pick) #[e.getArg! 1,e.getArg! 2,a,b,i,j])
  if e.isAppOfArity ``Core.req 4 then
    let some (b,h) ← flagPicks e.appFn!.appArg! | return none
    return some {expr := .app (.app e.appFn!.appFn! b) e.appArg!,proof? := some (← mkCongrFun (← mkCongrArg e.appFn!.appFn! h) e.appArg!)}
  return none

/-- A word whose bound is proved from its operands. The proof that simp leaves
    has the source in it, and with it that of every word the source names. -/
private def refitted (e : Expr) : Option Expr := do
  if !(e.isAppOfArity ``Word256.mk 3 && !e.appArg!.isAppOf ``Word256.bound) then none else return .app e.appFn! (← fits? (e.getArg! 1))

/-- simp can leave the source of a method in the instance of a test. -/
private def plainTests (e : Expr) : MetaM Expr := Core.transform e (post := fun e => do
  if let some w := refitted e then return .done w
  unless e.isAppOfArity ``_root_.ite 5 && (e.getArg! 1).isAppOfArity ``Eq 3 &&
    (e.getArg! 2).isAppOfArity ``instDecidableEqNat 2 do return .done e
  let p := e.getArg! 1
  let i := mkApp2 (mkConst ``instDecidableEqNat) (p.getArg! 1) p.appArg!
  return .done (mkAppN e.getAppFn (e.getAppArgs.set! 2 i)))

/-- An `if` between two values, before the rest of its method, or that is all of
    a View or Query, with the instance of its test as it now reads: simp rewrites a test and
    keeps the instance of the old one, and then no rule for the `if` applies. -/
private def retested (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if e.isAppOfArity ``_root_.ite 5 then
    let type ← whnfR (e.getArg! 0)
    unless [``IntN,``Word256,``Address,``Bool].any type.isAppOf do return none
    return ← own e
  let at_ ← if e.isAppOfArity ``Bind.bind 6 then pure 4
    else if e.isAppOfArity ``View.toTx 2 || e.isAppOfArity ``Query.toTx 2 then pure 1 else return none
  let a := (e.getArg! at_).consumeMData
  unless a.isAppOfArity ``_root_.ite 5 do return none
  let some (b,h) ← own a | return none
  let f ← withLocalDeclD `x (← inferType a) fun x => mkLambdaFVars #[x] (mkAppN e.getAppFn (e.getAppArgs.set! at_ x))
  return some (mkAppN e.getAppFn (e.getAppArgs.set! at_ b),← mkCongrArg f h)
where
  own (a : Expr) : MetaM (Option (Expr × Expr)) := do
    let want := mkApp (mkConst ``Decidable) (a.getArg! 1)
    if (← instantiateMVars (← inferType (a.getArg! 2))) == want then return none
    let some i ← synthInstance? want | return none
    if i == a.getArg! 2 then return none
    let args := a.getAppArgs
    return some (mkAppN a.getAppFn (args.set! 2 i),mkAppN (mkConst ``retest) #[args[0]!,args[1]!,args[2]!,i,args[3]!,args[4]!])

/-- The handler that the action `e` runs first, if it is one of `handlers`. -/
private def handlerOf (handlers : Array Name) (e : Expr) : Option Name := do
  let a := if e.isAppOfArity ``Bind.bind 6 then (e.getArg! 4).consumeMData else e
  let a := if a.isAppOfArity ``View.toTx 2 || a.isAppOfArity ``Query.toTx 2 then a.appArg!.consumeMData else a
  let a := if a.isAppOfArity ``liftM 5 then a.appArg!.consumeMData else a
  a.getAppFn.constName?.filter handlers.contains

/-- The number of a word that is a literal. -/
private def literal? (e : Expr) : Option Nat := do
  let e := e.consumeMData
  if e.isAppOfArity ``OfNat.ofNat 3 then return (← (e.getArg! 1).rawNatLit?) % 2^256 else none

/-- That the word `e` is a literal other than zero. -/
private def nonzero? (e : Expr) : MetaM (Option Expr) := do
  let some n := literal? e | return none
  if n == 0 then return none
  let p ← mkAppM ``Ne #[← mkAppM ``Word256.val #[e],mkNatLit 0]
  return some (← mkDecideProof p)

/-- A checked operation on two literals as the literal that comes out, unless
    it reverts. -/
private def folded (e : Expr) : MetaM (Option Simp.Result) := do
  let rules := [(``Surface.Checked.add,``Link.add_lits),(``Surface.Checked.sub,``Link.sub_lits),(``Surface.Checked.mul,``Link.mul_lits),
    (``Surface.Checked.div,``Link.div_lits),(``Surface.Checked.mod,``Link.mod_lits)]
  let some (op,rule) := rules.find? fun (op,_) => e.isAppOfArity op 7 | return none
  unless (e.getArg! 0).isConstOf ``Tx do return none
  let (x,y) := (e.getArg! 5,e.getArg! 6)
  let some a := literal? x | return none
  let some b := literal? y | return none
  unless ← isDefEq (← inferType x) (mkConst ``U256) do return none
  let c? : Option Nat := match op with
    | ``Surface.Checked.add => some (a+b)
    | ``Surface.Checked.sub => if b ≤ a then some (a-b) else none
    | ``Surface.Checked.mul => some (a*b)
    | ``Surface.Checked.div => if b == 0 then none else some (a/b)
    | _ => if b == 0 then none else some (a%b)
  let some c := c? | return none
  if 2^256 ≤ c then return none
  let word ← mkNumeral (mkConst ``U256) c
  let rule := mkApp3 (mkConst rule) x y word
  let .forallE _ holds _ _ ← inferType rule | return none
  let proof := mkApp rule (← mkDecideProof holds)
  let some (_,_,rhs) := (← inferType proof).eq? | return none
  return some {expr := rhs,proof? := some proof}

/-- The number that a closed term comes to. -/
private def closed? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  return (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} e)).rawNatLit?

/-- Replace an address with a carried word when its literal stride and
    endpoints fit. Rebuild the leave so the new pointer is an ordinary
    carried slot for both the reader and the backend. -/
private def addressTurn (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Link.loop 5 do return none
  let #[state,count,init,turn,rest] := e.getAppArgs | return none
  if (state.find? fun t => t.isConstOf ``Array || t.isConstOf ``List).isSome then return none
  let some n ← closed? count | return none
  unless n > 4 do return none
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let body := turn.beta #[i]
    let some addr := body.find? fun a => a.isAppOfArity ``wadd 2 &&
      a.appArg!.isAppOfArity ``wmul 2 && (a.appArg!.appFn!.appArg! == i || a.appArg!.appArg! == i) | return none
    -- A table index must stay related to the loop test. Replacing it
    -- with a fresh carried word would discard the upper bound.
    if (body.find? fun t =>
      ((t.isAppOfArity ``Link.peek 2 || t.isAppOfArity ``FromPure.tableWord 2) &&
        (t.appArg!.find? (· == addr)).isSome) ||
      (t.isAppOfArity ``Link.poke 3 && (t.appFn!.appArg!.find? (· == addr)).isSome)).isSome then
      return none
    let left := addr.appArg!.appArg! == i
    let start := addr.appFn!.appArg!
    let scale := if left then addr.appArg!.appFn!.appArg! else addr.appArg!.appArg!
    let some a ← closed? start | return none
    let some c ← closed? scale | return none
    unless a < W && c < W do return none
    let stride : DAG.Stride := if c > W/2 then ⟨true,W-c⟩ else ⟨false,c⟩
    unless stride.fits (DAG.bare [.num a,.num n]) [] 0 1 do return none
    let f ← withLocalDeclD `ptr (mkConst ``Nat) fun p =>
      mkLambdaFVars #[i,p] (body.replace fun t => if t == addr then some p else none)
    let h := mkAppN (mkConst (if left then ``Link.affineLeft else ``Link.affine)) #[state,count,start,scale,init,f,rest]
    let some (_,_,rhs) := (← inferType h).eq? | return none
    let rhs ← Meta.transform rhs (post := fun t => do
      -- The initial address is closed. Reduce its modulus here, since W
      -- itself cannot be an operand of a word instruction.
      if t.isAppOfArity ``Word256.mk 3 && (t.getArg! 1).isAppOf ``HMod.hMod then
        if let some v ← closed? (t.getArg! 1) then
          return .done (mkAppN t.getAppFn (t.getAppArgs.set! 1 (mkRawNatLit v)))
      if t.isAppOfArity ``Link.leave 3 && t.appFn!.appArg!.isLambda then
        let call := t.appFn!.appArg!.beta #[t.appArg!]
        if call.isApp && call.appFn!.isFVar && call.appArg!.isAppOf ``Prod.mk then
          return .done (← mkAppM ``Link.leave #[call.appFn!,call.appArg!])
      if t.isApp && t.getAppFn.isLambda then return .visit t.headBeta
      return .done t)
    return some {expr := rhs,proof? := some h}

/-- Try the straight expression for a short closed trip count. Only accept a
    turn that hands a value straight to its continuation. Branches, effects
    and arrays keep their loop. A shared expression counts once, so repeating
    a large term or another loop cannot silently expand the method. -/
private def fixedTurns (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``Link.loop 5 do return none
  let #[state,count,init,turn,rest] := e.getAppArgs | return none
  let some n ← closed? count | return none
  unless 2 ≤ n && n ≤ 4 do return none
  if (state.find? (·.isConstOf ``Array)).isSome || (turn.find? (·.isAppOf ``Link.loop)).isSome then return none
  let mut current := init
  for i in [:n] do
    let .lam _ _ body _ := (turn.beta #[mkNatLit i,current]).consumeMData | return none
    let body := body.consumeMData
    unless body.isAppOfArity ``Link.leave 3 && body.appFn!.appArg! == .bvar 0 &&
        !body.appArg!.hasLooseBVars do return none
    current := body.appArg!
  let flat := rest.beta #[current]
  let before ← (ShareCommon.shareCommon' e).numObjs
  let after ← (ShareCommon.shareCommon' flat).numObjs
  unless after ≤ before + 32 && after ≤ 512 do return none
  unless ← withTransparency .all (isDefEq e flat) do return none
  return some flat

/-- Forward literal cells while the array is private to a straight chain
    of reads and writes. The final term has to compute to the source. -/
private def fixedCells (e xs rest : Expr) : MetaM (Option Expr) := do
  let some n ← closed? (xs.getArg! 1) | return none
  unless n ≤ 32 do return none
  withLocalDeclD `cells (← inferType xs) fun v => do
    let mut cells := Array.replicate n xs.appArg!
    let mut t := rest.beta #[v]
    for _ in [:64] do
      t := t.consumeMData
      if !(collectFVars {} t).fvarSet.contains v.fvarId! then
        if ← withTransparency .all (isDefEq e t) then return some t
        return none
      if t.isAppOfArity ``_root_.ite 5 then
        let p := (t.getArg! 1).consumeMData
        unless p.isAppOfArity ``LT.lt 4 && p.appArg!.isAppOf ``Array.size && p.appArg!.appArg! == v do return none
        let some i ← closed? p.appFn!.appArg! | return none
        if i ≥ n then return none
        t := t.appFn!.appArg!
      else
        unless t.isAppOfArity ``Bind.bind 6 do return none
        let op := (t.getArg! 4).consumeMData
        let read := op.isAppOfArity ``Link.peek 2
        unless read || op.isAppOfArity ``Link.poke 3 || op.isAppOfArity ``Surface.Checked.set 7 do return none
        let access := if read then op else op.appFn!
        unless access.appFn!.appArg! == v do return none
        let some i ← closed? access.appArg! | return none
        let some value := cells[i]? | return none
        if read then t := t.appArg!.beta #[value]
        else
          cells := cells.set! i op.appArg!
          t := t.appArg!.beta #[v]
    return none

/-- Allocate repeated cells with the same checked writes as a push loop. -/
private def replicated (e : Expr) : MetaM (Option Simp.Result) := do
  let a := if e.isAppOfArity ``Bind.bind 6 then e.getArg! 4 else e
  let loop := e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5
  let branch := e.isAppOfArity ``_root_.ite 5
  unless e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``Tx.returnBytes 1 || loop || branch do return none
  let use := if loop then e.getArg! 2 else if branch then e.getArg! 1 else a
  let some xs := use.find? fun t => t.isAppOfArity ``Array.replicate 3 && !t.hasLooseBVars | return none
  unless (← isDefEq (xs.getArg! 0) (mkConst ``U256)) && (← Joining.isEntry (← inferType e)) do return none
  let rest ← withLocalDeclD `xs (← inferType xs) fun v => do
    let replace (x : Expr) := x.replace fun t => if t == xs then some v else none
    -- Equal initializers in successive loops can have distinct lifetimes.
    let body := if loop then mkAppN e.getAppFn (e.getAppArgs.set! 2 (replace use)) else
      -- A write returns a new value. A later occurrence of the initializer
      -- in its continuation denotes an independent allocation.
      e.replace fun t =>
        if t.isAppOfArity ``Bind.bind 6 then
          let action := (t.getArg! 4).consumeMData
          match action with
          | .app (.app (.app _ target) _) _ =>
            if (action.isAppOf ``Link.poke || action.isAppOf ``Surface.Checked.set) && target == xs then
              some (mkAppN t.getAppFn (t.getAppArgs.set! 4 (replace action)))
            else none
          | _ => none
        else if t == xs then some v else none
    mkLambdaFVars #[v] body
  if let some t ← fixedCells e xs rest then return some {expr := t}
  let h := mkApp3 (mkConst ``Link.replicated) (xs.getArg! 1) xs.appArg! rest
  let some (_,_,to) := (← inferType h).eq? | throwError "expected an equation"
  return some {expr := to,proof? := some h}

/-- Allocate the tables of a lifted entry or of a procedure that owns
    its tables. Skip subterms that cannot open another region. -/
def allocateCells (e : Expr) (config : Simp.Config) : MetaM Simp.Result := do
  let pre (x : Expr) : Simp.SimpM Simp.Step := do
    if (x.find? (·.isAppOf ``Array.replicate)).isNone then return .done {expr := x}
    if let some r ← replicated x then return .visit r
    return .continue
  let (result,_) ← Simp.main e (← Simp.mkContext config) (methods := {Simp.mkDefaultMethodsCore #[] with pre})
  return result

/-- An entry of a table of constants as a test of the index and a read. A
    mask on the index is its test, and an entry that is known is no read. -/
private def tabled (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Core.tableGet 4 && (e.getArg! 0).isConstOf ``Tx do return none
  -- Simp may come here before the operators of a word are those of numbers.
  let (t,i) := (e.appFn!.appArg!,e.appArg!.consumeMData)
  let i := if !i.isAppOfArity ``Word256.val 2 then i else
    let x := i.appArg!
    if x.isAppOfArity ``Word256.mk 3 then x.appFn!.appArg!
    else if x.isAppOfArity ``HAnd.hAnd 6 then mkApp2 (mkConst ``wand) (.app i.appFn! x.appFn!.appArg!) (.app i.appFn! x.appArg!)
    else i
  if t.hasFVar || t.hasMVar || t.hasLooseBVars then throwError "a table is a constant of the contract, a `table!`"
  let found ← entries (mkApp2 (mkConst ``Array.toList [0]) (mkConst ``Nat) t)
  if found.isEmpty then throwError "a table of constants has no entry"
  let xs := natList found.toList
  let is ← mkExpectedTypeHint (← mkEqRefl t) (← mkEq t (mkApp2 (mkConst ``List.toArray [0]) (mkConst ``Nat) xs))
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let n := mkRawNatLit found.size
  let known (rule : Expr) : MetaM (Option Simp.Result) := do
    let some (_,_,rhs) := (← instantiateMVars (← inferType rule)).eq? | throwError "expected an equation"
    return some {expr := rhs,proof? := some rule}
  if let some k ← closed? i then
    if let some x := found[k]? then
      return ← known (mkAppN (mkConst ``Link.table_at) #[t,xs,i,x,is,yes,← mkEqRefl (← mkAppM ``Option.some #[x])])
  if i.isAppOfArity ``wand 2 then
    if let some k ← closed? i.appArg! then
      if k < found.size then
        return ← known (mkAppN (mkConst ``Link.table_in) #[t,xs,i,is,yes,mkAppN (mkConst ``Link.mask_lt) #[i.appFn!.appArg!,i.appArg!,n,yes]])
  known (mkAppN (mkConst ``Link.table_eq) #[t,xs,mkNatLit found.size,i,is,yes,← mkEqRefl (mkNatLit found.size)])

/-- A comparison of two numbers that are literals, as True. A list that a loop
    writes keeps each test of its turn, and no code tests a literal. -/
private def compared (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 do return none
  unless (e.getArg! 0).isConstOf ``Nat do return none
  let number (x : Expr) : MetaM (Option Nat) := do
    if x.isAppOfArity ``Word256.val 2 then return literal? x.appArg!
    if let some n := x.rawNatLit? then return some n
    getNatValue? x
  let some a ← number (e.getArg! 2) | return none
  let some b ← number (e.getArg! 3) | return none
  unless (if e.isAppOf ``LT.lt then decide (a < b) else decide (a ≤ b)) do return none
  return some {expr := mkConst ``True,proof? := some (← mkAppM ``eq_true #[← mkDecideProof e])}

/-- A checked product, quotient or remainder as a test and a word. A literal
    other than zero is the operand to divide by, and needs no test. -/
private def arithmetic (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Surface.Checked.mul 7 || e.isAppOfArity ``Surface.Checked.div 7 || e.isAppOfArity ``Surface.Checked.mod 7 do return none
  unless (e.getArg! 0).isConstOf ``Tx && (← isDefEq (e.getArg! 3) (mkConst ``U256)) do return none
  let (a,b) := (e.getArg! 5,e.getArg! 6)
  let proof ← if e.isAppOf ``Surface.Checked.mul then
      if a == b then pure (mkApp (mkConst ``square) a) else
      match ← nonzero? a,← nonzero? b with
      | some h,_ => pure (mkApp3 (mkConst ``Link.mul_left) a b h)
      | _,some h => pure (mkApp3 (mkConst ``Link.mul_right) a b h)
      | _,_ => pure (mkApp2 (mkConst ``Link.mul) a b)
    else
      let (known,tested) := if e.isAppOf ``Surface.Checked.div then (``Link.div_known,``Link.div) else (``Link.mod_known,``Link.mod)
      match ← nonzero? b with
      | some h => pure (mkApp3 (mkConst known) a b h)
      | none => pure (mkApp2 (mkConst tested) a b)
  let some (_,_,rhs) := (← instantiateMVars (← inferType proof)).eq? | throwError "expected an equation"
  return some {expr := rhs,proof? := some proof}

/-- The word of a signed number that depends on nothing. -/
private def signedLiteral? (bits x : Expr) : MetaM (Option Nat) := do
  if x.hasFVar || x.hasMVar || x.hasLooseBVars then return none
  let v ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} (mkApp2 (mkConst ``IntN.val) bits x))
  return v.rawNatLit?

/-- One of two values, with their difference written one way round, so that
    `if p then a else b` and `if p then b else a` compute it once. -/
private def picked (e : Expr) : MetaM (Option Simp.Result) := do
  let some (_,m,n) := e.app3? ``Link.mixed | return none
  let proof := mkAppN (mkConst (if n.lt m then ``Link.mixed_turned else ``Link.mixed_as)) e.getAppArgs
  let some (_,_,to) := (← inferType proof).eq? | return none
  return some {expr := to,proof? := some proof}

/-- Signed arithmetic and the casts, lifted from `May`: each as a test and a
    word. A constant operand can leave out a part of the test. -/
private def signed (e : Expr) : MetaM (Option Simp.Result) := do
  let e := e.consumeMData
  if e.isAppOfArity ``IntN.val 2 then
    if e.appArg!.isAppOf ``IntN.mk then return none
    let some n ← signedLiteral? (e.getArg! 0) e.appArg! | return none
    let n := mkNatLit n
    return some {expr := n,proof? := some (← mkExpectedTypeHint (← mkEqRefl n) (← mkEq e n))}
  unless [``liftM,``monadLift,``MonadLiftT.monadLift].any e.isAppOf && e.getAppNumArgs > 0 do return none
  let x := e.appArg!.consumeMData
  let lit (n : Nat) := mkNatLit n
  let refl (n : Nat) := mkEqRefl (lit n)
  let casts := [``IntN.toInt,``IntN.toUint,``Word256.toInt,``Word256.toUint]
  let ops := [``HAdd.hAdd,``HSub.hSub,``HMul.hMul,``HDiv.hDiv,``HMod.hMod]
  let some proof ← (do
    if casts.any x.isAppOf then
      let args := x.getAppArgs
      let some m ← getNatValue? args[args.size-2]! | throwError "a cast names a literal width, not {args[args.size-2]!}"
      unless m % 8 == 0 && 8 ≤ m && m ≤ 256 do throwError "a cast is to a width of 8, 16, .. or 256 bits, not {m}"
      let v := args.back!
      if x.isAppOfArity ``Word256.toInt 2 then
        return some (← mkAppM ``Link.word_signed #[args[0]!,lit (2^(m-1)-1),v,← refl (2^(m-1)-1)])
      if x.isAppOfArity ``Word256.toUint 2 then
        return some (← mkAppM ``Link.word_narrower #[args[0]!,lit (2^m-1),v,← refl (2^m-1)])
      let most := 2^(min m 255)-1
      if x.isAppOfArity ``IntN.toUint 3 then
        return some (← mkAppM ``Link.int_unsigned #[args[1]!,lit most,v,← refl most])
      let some n ← getNatValue? args[0]! | throwError "a signed word has a literal width, not {args[0]!}"
      if n ≤ m then return some (← mkAppM ``Link.int_wider #[args[1]!,v,← mkDecideProof (← mkAppM ``LE.le #[args[0]!,args[1]!])])
      let wide ← mkDecideProof (mkNot (← mkAppM ``LE.le #[args[0]!,args[1]!]))
      return some (← mkAppM ``Link.int_narrower #[args[1]!,lit (256-m),v,wide,← refl (256-m)])
    let some op := ops.find? (x.isAppOfArity · 6) | return none
    let type ← whnfR (x.getArg! 0)
    unless type.isAppOfArity ``IntN 1 && x.appArg!.hasMVar == false do return none
    let some n ← getNatValue? type.appArg! | throwError "a signed word has a literal width, not {type.appArg!}"
    let (a,b) := (x.getArg! 4,x.getArg! 5)
    let val (a : Expr) := mkApp2 (mkConst ``IntN.val) type.appArg! a
    let word (f : Name) := mkApp2 (mkConst f) (val a) (val b)
    -- The word that comes out, and that it is the one of the operation.
    let result (v is lt : Expr) := do
      return (mkApp3 (mkConst ``Word256.mk) (mkConst ``Domain.uint) v (← mkAppM ``Link.bounded #[is,lt]),is)
    let extended (f whole : Name) := do
      let raw := word f
      let lt := mkApp2 (mkConst ``signExtend_lt) type.appArg! raw
      if n == 256 then return ← result raw (mkApp2 (mkConst whole) (val a) (val b)) lt
      let v := mkApp2 (mkConst ``sarW) (lit (256-n)) (mkApp2 (mkConst ``wshl) (lit (256-n)) raw)
      result v (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``signExtend) type.appArg! raw) v)) lt
    let least := 2^256 - 2^(n-1)
    let top := 2^256 - 1
    let a? ← signedLiteral? type.appArg! a
    let b? ← signedLiteral? type.appArg! b
    -- That operand `x` is none of the two numbers, where it is a constant.
    let other (x p : Expr) (other : Expr) : MetaM Expr := do
      mkDecideProof (mkAnd (← mkAppM ``Ne #[val x,p]) (← mkAppM ``Ne #[val x,other]))
    let minusOne ← mkAppM ``HSub.hSub #[mkConst ``W,mkNatLit 1]
    let full := #[lit least,lit top,← refl least,← refl top]
    let apply (rule : Name) (c is : Expr) (more : Array Expr := #[]) : MetaM Expr :=
      mkAppM rule (#[a,b,c] ++ more ++ #[is])
    match op with
    | ``HAdd.hAdd => let (c,is) ← extended ``wadd ``Link.whole_add; return some (← apply ``Link.int_add c is)
    | ``HSub.hSub => let (c,is) ← extended ``wsub ``Link.whole_sub; return some (← apply ``Link.int_sub c is)
    | ``HMul.hMul =>
      let (c,is) ← extended ``wmul ``Link.whole_mul
      if a?.any fun a => a != 0 && a != top then
        return some (mkApp (← apply ``Link.int_mul_left c is) (← other a (mkNatLit 0) minusOne))
      if b?.any (· != least) then
        let low := mkApp2 (mkConst ``wsub) (mkNatLit 0) (mkApp2 (mkConst ``wshl) (← mkAppM ``HSub.hSub #[type.appArg!,mkNatLit 1]) (mkNatLit 1))
        return some (mkApp (← apply ``Link.int_mul_right c is) (← mkDecideProof (← mkAppM ``Ne #[val b,low])))
      return some (← apply ``Link.int_mul c is full)
    | ``HDiv.hDiv =>
      let (c,is) ← extended ``sdivW ``Link.whole_div
      if b?.any fun b => b != 0 && b != top then
        return some (mkApp (← apply ``Link.int_div_known c is) (← other b (mkNatLit 0) minusOne))
      return some (← apply ``Link.int_div c is full)
    | _ =>
      let v := word ``smodW
      let (c,is) ← result v (← mkEqRefl v) (mkApp2 (mkConst ``Kernel.smodW_lt) (val a) (val b))
      if b?.any (· != 0) then
        return some (mkApp (← apply ``Link.int_mod_known c is) (← mkDecideProof (← mkAppM ``Ne #[val b,mkNatLit 0])))
      return some (← apply ``Link.int_mod c is)) | return none
  let some (_,lhs,rhs) := (← instantiateMVars (← inferType proof)).eq? | throwError "expected an equation"
  unless ← isDefEq lhs e do return none
  return some {expr := rhs,proof? := some proof}

/-- How a loop's state is one of U256 values, or nothing if it is one or can be
    none. A list comes last, after all the words. -/
private partial def lane? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  if ← holds type then return ← behind type
  if type.isAppOfArity ``Prod 2 then
    let (a,b) := (type.getArg! 0,type.appArg!)
    let (l,r) := (← lane? a,← lane? b)
    if l.isNone && r.isNone then return none
    return some (← mkAppM ``Link.Lane.pair #[l.getD (same a),r.getD (same b)])
  if type.isConstOf ``Address then return mkConst ``Link.Lane.addr
  if type.isConstOf ``Bool then return mkConst ``Link.Lane.flag
  if type.isAppOfArity ``IntN 1 then return mkApp (mkConst ``Link.Lane.int) type.appArg!
  if type.isAppOfArity ``Word256 1 && !type.appArg!.isConstOf ``Domain.uint then
    return mkApp (mkConst ``Link.Lane.word) type.appArg!
  return none
where
  isList (type : Expr) : MetaM Bool := do
    let type ← whnfR type
    return type.isAppOf ``List || type.isAppOf ``Array
  count (type : Expr) : MetaM Nat := do
    let type ← whnfR type
    if type.isAppOfArity ``Prod 2 then return (← count (type.getArg! 0)) + (← count type.appArg!)
    return if ← isList type then 1 else 0
  holds (type : Expr) : MetaM Bool := return (← count type) != 0
  words (type : Expr) : MetaM Expr := do
    if ← holds type then throwError "a loop has each list as a variable of its own"
    return (← lane? type).getD (same type)
  same (type : Expr) : Expr := mkApp (mkConst ``Link.Lane.same) type
  behind (type : Expr) : MetaM (Option Expr) := do
    let lists ← count type
    if lists == 0 then return none
    if lists > 2 then throwError "a loop writes at most two lists"
    if ← isList type then return some (mkApp (mkConst ``Link.Lane.only) (← whnfR type))
    let (a,b) := (type.getArg! 0,type.appArg!)
    if lists == 2 then
      if (type.find? (·.isConstOf ``Array)).isSome && (type.find? (·.isConstOf ``List)).isSome then
        throwError "a loop cannot carry a growing list alongside a fixed table"
      if ← isList a then return some (← mkAppM ``Link.Lane.before #[← full b])
      if (← count b) != 2 then throwError "a loop has each list as a variable of its own"
      let b' ← whnfR b
      if ← isList (b'.getArg! 0) <&&> isList b'.appArg! then
        return ← (← lane? a).mapM fun l => mkAppM ``Link.Lane.pair #[l,same b]
      return some (← mkAppM ``Link.Lane.behind #[← words a,← full b])
    if ← isList b then
      if !(← holds a) && (← lane? a).isNone then return none
      return some (← mkAppM ``Link.Lane.final #[← whnfR b,← words a])
    if ← isList a then return some (← mkAppM ``Link.Lane.first #[← whnfR a,← words b])
    if ← holds b then
      let some r ← behind b | return some (← mkAppM ``Link.Lane.behind #[← words a,← mkAppM ``Link.Lane.final #[← whnfR (← whnfR b).appArg!,← words (← whnfR b).appFn!.appArg!]])
      return some (← mkAppM ``Link.Lane.behind #[← words a,r])
    throwError "a loop has its list as a variable of its own"
  -- One whose lists stand last already is as it is.
  full (type : Expr) : MetaM Expr := return (← behind type).getD (same type)

/-- Look through projections of a procedure for a bound without
    replacing the call in the expression that the reader will reify. -/
private partial def wordProjection (x : Expr) : MetaM (Option Expr) := do
  let x := x.consumeMData
  if x.isAppOfArity ``Prod.fst 3 || x.isAppOfArity ``Prod.snd 3 then
    let some pair ← wordProjection x.appArg! | return none
    return some (partOf pair (if x.isAppOf ``Prod.fst then 0 else 1))
  if let .proj ``Prod i a := x then
    let some pair ← wordProjection a | return none
    return some (partOf pair i)
  let some name := x.getAppFn.constName? | return none
  unless (wordBodies.getState (← getEnv)).contains name do return none
  return some ((← getConstInfo name).value!.beta x.getAppArgs)

private partial def carryBound (x : Expr) : MetaM (Option Expr) := do
  if x.isAppOfArity ``Link.held 4 then
    let some h ← carryBound x.appArg! | return none
    return some (mkApp (mkAppN (mkConst ``Link.held_lt) x.getAppArgs) h)
  if let some y ← wordProjection x then return ← carryBound y
  if x.isAppOfArity ``_root_.ite 5 then
    let some a ← carryBound (x.getArg! 3) | return none
    let some b ← carryBound x.appArg! | return none
    return some (mkAppN (mkConst ``choice_small) #[x.getArg! 1,x.getArg! 2,x.getArg! 3,x.appArg!,a,b])
  if x.isAppOfArity ``decision 3 then
    let some a ← carryBound (x.getArg! 1) | return none
    let some b ← carryBound x.appArg! | return none
    return some (mkApp5 (mkConst ``chooseBound) (x.getArg! 0) (x.getArg! 1) x.appArg! a b)
  if x.isAppOfArity ``wxor 2 then
    let some a ← carryBound (x.getArg! 0) | return none
    let some b ← carryBound x.appArg! | return none
    return some (mkApp4 (mkConst ``Link.xor_lt) (x.getArg! 0) x.appArg! a b)
  bounded? x

private def maskChoice (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``decision 3 do return none
  let x := e.getArg! 1
  let y := e.appArg!
  let some hx ← carryBound x | return none
  let some hy ← carryBound y | return none
  let h := mkApp5 (mkConst ``maskDecision) (e.getArg! 0) x y hx hy
  return some {expr := (← inferType h).appArg!, proof? := some h}

private def tableWord (v : Expr) : MetaM (Option Expr) := do
  let some h ← carryBound v | return none
  return some (mkApp3 (mkConst ``Word256.mk) (mkConst ``Domain.uint) v h)

private def natTable (e : Expr) : MetaM (Option Simp.Result) := do
  let rewrite (h : Expr) : MetaM (Option Simp.Result) := do
    let some (_,_,to) := (← inferType h).eq? | return none
    return some {expr := to,proof? := some h}
  if e.isAppOfArity ``Array.replicate 3 && (e.getArg! 0).isConstOf ``Nat then
    let some x ← tableWord e.appArg! | return none
    return ← rewrite (mkApp2 (mkConst ``Link.asNats_replicate) (e.getArg! 1) x)
  if e.isAppOfArity ``Array.set! 4 && (e.getArg! 1).isAppOf ``Link.asNats then
    let some x ← tableWord e.appArg! | return none
    return ← rewrite (mkApp3 (mkConst ``Link.asNats_set) (e.getArg! 1).appArg! (e.getArg! 2) x)
  unless e.isAppOfArity ``Surface.StdDo.uncheckedRead 4 do return none
  unless (← whnfR (e.getArg! 0)).isConstOf ``Nat do return none
  let t := e.appFn!.appArg!
  if t.isAppOf ``Link.asNats then return ← rewrite (mkApp2 (mkConst ``Link.asNats_get) t.appArg! e.appArg!)
  unless t.isAppOf ``List.toArray || t.isAppOf ``Array.mk do return none
  let mut vs := #[]
  let mut xs := t.appArg!
  while xs.isAppOf ``List.cons do
    let some v ← tableWord xs.appFn!.appArg! | return none
    vs := vs.push v
    xs := xs.appArg!
  unless xs.isAppOf ``List.nil && !vs.isEmpty do return none
  let mut table := mkApp3 (mkConst ``Array.replicate [0]) (mkConst ``U256) (mkNatLit vs.size) vs[0]!
  for v in vs, i in [:vs.size] do
    if v != vs[0]! then table := mkApp4 (mkConst ``Array.set! [0]) (mkConst ``U256) table (mkNatLit i) v
  return ← rewrite (mkApp2 (mkConst ``Link.asNats_get) table e.appArg!)

/-- Name the first array operation whose inputs are in scope. Process nested
    operations first, so a write sees all reads of the preceding value. -/
private def cellAction (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Bind.bind 6 || e.isAppOfArity ``_root_.ite 5 || e.isAppOf ``Link.loop ||
      e.isAppOf ``Link.filled || e.isAppOf ``Link.leave || e.isAppOf ``Pure.pure do return none
  let op (x : Expr) := !x.hasLooseBVars && (x.isAppOfArity ``Link.cell 2 ||
    (x.isAppOfArity ``Array.set! 4 && (x.getArg! 0).isConstOf ``U256))
  let use := if e.isAppOf ``Bind.bind then e.getArg! 4 else
    if e.isAppOf ``_root_.ite then e.getArg! 1 else e
  let some a := use.find? op | return none
  unless ← Joining.isEntry (← inferType e) do return none
  let mut a := a
  while true do
    let some b := a.getAppArgs.findSome? (·.find? op) | break
    a := b
  let mut aliases := #[a]
  if a.isAppOf ``Link.cell then
    let candidates ← IO.mkRef #[]
    e.forEach fun t => do
      if op t && t.isAppOf ``Link.cell && t != a then candidates.modify (·.push t)
    for t in ← candidates.get do
      if ← withReducible (isDefEq a t) then aliases := aliases.push t
  let rest ← withLocalDeclD `result (← inferType a) fun v =>
    mkLambdaFVars #[v] (e.replace fun t => if aliases.contains t then some v else none)
  let h := if a.isAppOf ``Link.cell then mkApp3 (mkConst ``Link.takeCell) (a.getArg! 0) a.appArg! rest
    else mkApp4 (mkConst ``Link.writeCell) (a.getArg! 1) (a.getArg! 2) a.appArg! rest
  return some {expr := (← inferType h).appArg!,proof? := some h}

/-- Give the loop word slots for its Nat components. An Option may be
    elided only when it decodes to the same value on every back edge.
    The equality checked here and the kernel proof both enforce this. -/
private partial def narrowLoop (e : Expr) : MetaM (Option Simp.Result) := do
  let filled := e.isAppOfArity ``Link.filled 5
  unless filled || e.isAppOfArity ``Link.loop 5 do return none
  unless component (fun t => t.isConstOf ``Nat || t.isAppOf ``Option ||
      (t.isAppOf ``Array && t.appArg!.isConstOf ``Nat)) (← whnfR (e.getArg! 0)) do return none
  let #[ty,n,init,turn,rest] := e.getAppArgs | return none
  -- An inner initializer may still refer to an outer Nat. Revisit it
  -- after the outer state is unpacked and its bounds are available.
  let some init' ← observing? (pack ty init) | return none
  let ty' ← packedTy ty
  let unpack ← withLocalDeclD `x ty' fun x => do mkLambdaFVars #[x] (← get ty init x)
  let nextTy (a : Expr) := do mkArrow a (← mkArrow (mkConst ``Own) (mkConst ``Run))
  let ways (ty : Expr) (k : Array Expr → MetaM (Expr × Expr)) := do
    let t ← nextTy ty
    withLocalDeclD `next t fun a => if filled then withLocalDeclD `out t fun b => k #[a,b] else k #[a]
  let (turn',same) ← withLocalDeclD `i (mkConst ``Nat) fun i => withLocalDeclD `a ty' fun a => do
    ways ty fun next => ways ty' fun go => do
      let src := onState turn (#[i,unpack.beta #[a]] ++ next)
      let ctx ← Simp.mkContext {}
      let base := Simp.mkDefaultMethodsCore #[]
      let post (x : Expr) : Simp.SimpM Simp.Step := do
        if let some r ← natTable x then return .visit r
        if let some r ← narrowLoop x then return .visit r
        base.post x
      let (inner,_) ← Simp.main src ctx (methods := {base with post})
      let dst ← Meta.transform inner.expr (pre := fun t => do
        if t.isAppOfArity ``Link.leave 3 then
          if let some j := next.idxOf? t.appFn!.appArg! then
            let x ← pack ty t.appArg!
            if component (·.isAppOf ``Option) (← whnfR ty) then
              unless ← withTransparency .all (isDefEq (unpack.beta #[x]) t.appArg!) do
                throwError "the loop state cannot be recovered from its word slots"
            return .done (mkApp3 (mkConst ``Link.leave) ty' go[j]! x)
        return .continue)
      -- Loop arithmetic often shares subexpressions. A tree walk for each
      -- continuation can take exponential time even when none remains.
      let free := (collectFVars {} dst).fvarSet
      if next.any (free.contains ·.fvarId!) then throwError "a loop continuation is not fully applied"
      return (← mkLambdaFVars (#[i,a] ++ go) dst,← mkLambdaFVars (#[i,a] ++ next) (← inner.getProof))
  let h := mkAppN (mkConst (if filled then ``Link.filledWords else ``Link.asWords)) #[ty,ty',unpack,n,init',turn,rest,turn',same]
  let some (_,_,rhs) := (← inferType h).eq? | throwError "expected an equation"
  return some {expr := rhs,proof? := some h}
where
  -- The initial value may have an ABI decoder type. The loop body uses
  -- its declared type, including its Carried instance.
  packedTy (ty : Expr) : MetaM Expr := do
    let ty ← whnfR ty
    if ty.isAppOfArity ``Prod 2 then return mkApp2 (mkConst ``Prod [0,0]) (← packedTy (ty.getArg! 0)) (← packedTy ty.appArg!)
    if ty.isAppOf ``Option then return mkConst ``PUnit [.succ .zero]
    if ty.isAppOf ``Array && ty.appArg!.isConstOf ``Nat then return mkApp (mkConst ``Array [0]) (mkConst ``U256)
    if ty.isConstOf ``Nat then return mkConst ``U256
    return ty
  pack (ty x : Expr) : MetaM Expr := do
    let ty ← whnfR ty
    if ty.isAppOfArity ``Prod 2 then
      return mkApp4 (mkConst ``Prod.mk [0,0]) (← packedTy (ty.getArg! 0)) (← packedTy ty.appArg!)
        (← pack (ty.getArg! 0) (partOf x 0)) (← pack ty.appArg! (partOf x 1))
    if ty.isAppOf ``Option then return mkConst ``PUnit.unit [.succ .zero]
    if ty.isAppOf ``Array && ty.appArg!.isConstOf ``Nat then
      let x ← whnfHead x
      unless x.isAppOf ``Link.asNats do throwError "the table on this loop edge needs bounded words"
      return x.appArg!
    if !ty.isConstOf ``Nat then return x
    let x ← whnfHead x
    let some small ← carryBound x | throwError "cannot show that the loop value fits in one word: {x}"
    return mkApp3 (mkConst ``Word256.mk) (mkConst ``Domain.uint) x small
  get (ty init x : Expr) : MetaM Expr := do
    let ty ← whnfR ty
    if ty.isAppOfArity ``Prod 2 then
      return ← mkAppM ``Prod.mk #[← get (ty.getArg! 0) (partOf init 0) (← mkAppM ``Prod.fst #[x]),
        ← get ty.appArg! (partOf init 1) (← mkAppM ``Prod.snd #[x])]
    if ty.isAppOf ``Option then return init
    if ty.isAppOf ``Array && ty.appArg!.isConstOf ``Nat then return mkApp (mkConst ``Link.asNats) x
    if !ty.isConstOf ``Nat then return x
    return mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) x
  whnfHead (x : Expr) : MetaM Expr := do
    let x := x.consumeMData.headBeta
    if x.isProj || x.isAppOf ``Prod.fst || x.isAppOf ``Prod.snd then
      if let some v ← reduceProj? x then return v
    return x

/-- A comparison against a word selected by an equality mask can be
    constant even though the mask itself is unknown. Check both cases
    before the decision pass turns the comparison into a branch. -/
private def foldMask (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``weq 2 && !e.appArg!.hasFVar do return none
  let v := e.getArg! 0
  unless v.isAppOfArity ``wxor 2 && v.appArg!.isAppOfArity ``wmul 2 do return none
  let cond := v.appArg!.getArg! 0
  unless cond.isAppOfArity ``weq 2 do return none
  let f ← withLocalDeclD `b (mkConst ``Nat) fun b =>
    mkLambdaFVars #[b] (e.replace fun t => if t == cond then some b else none)
  if f.hasFVar || f.hasMVar || (f.find? (·.isConstOf ``Link.held)).isSome then return none
  let a := f.beta #[mkNatLit 0]
  let b := f.beta #[mkNatLit 1]
  let some x := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} a)).rawNatLit? | return none
  let some y := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} b)).rawNatLit? | return none
  if x != y then return none
  let w := mkNatLit x
  let r := mkAppN (mkConst ``underMask) (cond.getAppArgs ++ #[f,w,← mkEqRefl w,← mkEqRefl w])
  return some {expr := w, proof? := some r}

/-- Lower all the words of the first decision together. Its operands can
    use earlier decisions, so take an innermost one. Only take decisions
    needed by this step. No other arm should pay for them. -/
private def choiceAction (e : Expr) : MetaM (Option Simp.Result) := do
  let some a := (if e.isAppOfArity ``Bind.bind 6 then some (e.getArg! 4)
    else if e.isAppOfArity ``_root_.ite 5 then some (e.getArg! 1)
    else if e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5 then some e.appFn!.appFn!
    else if e.isAppOfArity ``Link.leave 3 || e.isAppOfArity ``Pure.pure 4 then some e.appArg!
    else none) | return none
  let ready (t : Expr) := t.isAppOfArity ``decision 3 && !t.hasLooseBVars &&
    !t.getAppArgs.any (fun x => (x.find? (·.isAppOfArity ``decision 3)).isSome)
  let some q := a.find? ready | return none
  unless ← Joining.isEntry (← inferType e) do return none
  let c := q.getArg! 0
  if !c.hasFVar && !c.hasMVar && (c.find? (·.isConstOf ``Link.held)).isNone then
    let v ← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} c)
    if let some k := v.rawNatLit? then
      let chosen := q.getArg! (if k == 0 then 2 else 1)
      return some {expr := e.replace fun t => if t == q then some chosen else none}
  let mut qs := #[q]
  while true do
    let some r := a.find? (fun t => ready t && t.getArg! 0 == c && !qs.contains t) | break
    qs := qs.push r
  let expose (n : Expr) : MetaM Expr := do
    if !n.isProj && !(← isProjectionFn (n.getAppFn.constName?.getD .anonymous)) then return n
    withCanUnfoldPred (fun _ d => pure (d.name != ``Word256.val && !isOperation d.name)) (whnf n)
  let mut bundle := none
  for t in qs.reverse do
    let x ← expose (t.getArg! 1)
    let y ← expose t.appArg!
    let some hx ← carryBound x | return none
    let some hy ← carryBound y | return none
    let h := mkApp5 (mkConst ``chooseWord) c x y hx hy
    bundle ← match bundle with
      | none => pure (some h)
      | some hs => some <$> mkAppM ``chooseMore #[h,hs]
  let some h := bundle | return none
  let some (ty,_,_) := (← inferType h).eq? | throwError "expected a word tuple"
  let k ← withLocalDeclD `ws ty fun ws => do
    let mut rest := ws
    let mut args := #[]
    for i in [:qs.size] do
      if i+1 == qs.size then args := args.push (wordAsNat rest)
      else
        args := args.push (wordAsNat (← mkAppM ``Prod.fst #[rest]))
        rest ← mkAppM ``Prod.snd #[rest]
    let changed := e.replace fun t => do
      if t.isAppOfArity ``chooseBound 5 then
        let i ← qs.idxOf? (mkApp3 (mkConst ``decision) (t.getArg! 0) (t.getArg! 1) (t.getArg! 2))
        return mkApp2 (mkConst ``Word256.bound) (mkConst ``Domain.uint) args[i]!.appArg!
      return args[← qs.idxOf? t]!
    let fixed ← Core.transform changed (post := fun t => do
      if let some r := refitted t then return .done r
      return .done t)
    mkLambdaFVars #[ws] fixed
  let proof ← mkAppM ``chooseTogether #[h,k]
  return some {expr := (← inferType proof).appArg!,proof? := some proof}

private def recoded (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5 do return none
  let some l ← lane? (e.getArg! 0) | return none
  let proof ← mkAppM (if e.isAppOf ``Link.loop then ``Link.recoded else ``Link.filled_recoded) (#[l] ++ e.getAppArgs.extract 1 5)
  let some (_,_,rhs) := (← inferType proof).eq? | throwError "expected an equation"
  return some {expr := rhs,proof? := some proof}

/-- The helpers that `roots` use, directly or not: the definitions of this
    package, which are opened without `tx_inline`. What else a file defines is
    no helper: types, instances, projections and what Lean adds to a
    definition. One that calls itself and is an action would be opened
    without end. A function of words may: the reader opens it a call at a
    time where the arguments are known. Initcode that follows the code stays a
    name, by which the exporter finds it. -/
private def helpers (roots : Array Name) (at_ : Name → Option Syntax) : MetaM (Array Name) := do
  let mut found := #[]
  let images ← IO.mkRef ({} : NameSet)
  let mut seen : NameSet := roots.foldl (·.insert ·) {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let c := pending.head!
      pending := pending.tail!
      let env ← getEnv
      let .defnInfo info ← getConstInfo c | continue
      info.value.forEach fun e => do
        if e.isAppOfArity ``embed 2 then (e.getArg! 0).constName?.forM fun c => images.modify (·.insert c)
      for d in info.value.getUsedConstants do
        if seen.contains d then continue
        if let some m := env.getModuleIdxFor? d then
          if [`Tarn,`Lean,`Init,`Std].contains env.header.moduleNames[m.toNat]!.getRoot then continue
        seen := seen.insert d
        let some (.defnInfo info) := env.find? d | continue
        if (privateToUserName d).isInternalDetail || (← isInstance d) || (← isProjectionFn d) || (← isMatcher d) ||
          isAuxRecursor env d || isNoConfusion env d || info.type.getForallBody.isSort then continue
        -- A table stays a name until an entry is read.
        if info.type == mkApp (mkConst ``Array [0]) (mkConst ``Nat) then continue
        if ← isRecursiveDefinition d then
          let r := info.type.getForallBody
          unless [``Tx,``View,``Query].any r.isAppOf do continue
          let text := m!"{.ofConstName d}{← declared d} calls itself, and an action cannot. Write it as a loop: `for i in [0:n] do`."
          match at_ root with
          | some s => throwErrorAt s text
          | none => throwError text
        found := found.push d
        pending := d :: pending
  let images ← images.get
  return found.filter (!images.contains ·)

/-- The casts that name their width. -/
private def casts : Array Name :=
  #[``IntN.neg,``IntN.toI256,``IntN.toI8,``IntN.toI16,``IntN.toI24,``IntN.toI32,``IntN.toI56,``IntN.toI64,``IntN.toI128,
    ``IntN.toU8,``IntN.toU16,``IntN.toU24,``IntN.toU32,``IntN.toU64,``IntN.toU128,``IntN.toU160,``IntN.toU256,
    ``Word256.toI8,``Word256.toI16,``Word256.toI24,``Word256.toI32,``Word256.toI56,``Word256.toI64,``Word256.toI128,``Word256.toI256,
    ``Word256.toU8,``Word256.toU16,``Word256.toU24,``Word256.toU32,``Word256.toU64,``Word256.toU128,``Word256.toU160]

/-- What is no shorter with a name: a constant, a variable, a part of one or
    one of them with another type. -/
private partial def isPlain (e : Expr) : Bool :=
  let e := e.consumeMData
  if !e.hasFVar then true else match e with
  | .fvar _ => true
  | .proj _ _ x => isPlain x
  | _ =>
    if e.isAppOfArity ``Word256.mk 3 then isPlain (e.getArg! 1)
    else if e.isAppOfArity ``IntN.mk 3 then isPlain (e.getArg! 1)
    else [``Word256.val,``IntN.val,``Address.val,``Prod.fst,``Prod.snd].any e.isAppOf && isPlain e.appArg!

/-- How often `e` has the bound variable `i`, up to twice. What a proof says
    of it and how a test of it is decided are no use of it. -/
private partial def timesUsed (e : Expr) (i : Nat) : Nat :=
  if !e.hasLooseBVar i then 0
  else if e.isAppOfArity ``Word256.mk 3 || e.isAppOfArity ``IntN.mk 3 then timesUsed (e.getArg! 1) i
  else if e.isAppOfArity ``Decidable.decide 2 then timesUsed (e.getArg! 0) i
  else if e.isAppOfArity ``_root_.ite 5 then
    add (timesUsed (e.getArg! 1) i) fun _ => add (timesUsed (e.getArg! 3) i) fun _ => timesUsed e.appArg! i
  else match e with
  | .bvar _ => 1
  | .app f a => add (timesUsed f i) fun _ => timesUsed a i
  | .lam _ _ b _ => timesUsed b (i+1)
  | .letE _ _ v b _ => add (timesUsed v i) fun _ => timesUsed b (i+1)
  | .mdata _ e | .proj _ _ e => timesUsed e i
  | _ => 0
where add (n : Nat) (more : Unit → Nat) : Nat := if n ≥ 2 then n else n + more ()

/-- `e` with the proofs that Lean put into lemmas of their own written out,
    and there and elsewhere `x` for `v`: those lemmas have the value of a `let`
    and not its name. Each part is looked at once, however often it occurs. -/
private def withProofs (e : Expr) (v x : Option Expr := none) : MetaM Expr := do
  let env ← getEnv
  Core.transform e (post := fun e => return .done (if some e == v then x.getD e else e)) (pre := fun e => do
    let .const c us := e.getAppFn | return .continue
    let .str _ s := c | return .continue
    unless s.startsWith "_proof_" do return .continue
    let some (.thmInfo info) := env.find? c | return .continue
    return .visit (info.value.instantiateLevelParams info.levelParams us |>.beta e.getAppArgs))

/-- Whether `e` has a type, as far as a little work can tell. A `let` whose
    body has none with a variable for its value, or where it takes too long to
    say, is written out as simp does it. That is the same source, longer: the
    kernel checks the equality to the entry either way. -/
private def hasType (e : Expr) : MetaM Bool :=
  withCurrHeartbeats <| withTheReader Core.Context ({· with maxHeartbeats := 20000000}) do
    tryCatchRuntimeEx (isTypeCorrect e) fun _ => return false

/-- The word `v` of the type `type` as a U256, and the way back. -/
private def asUint (type v : Expr) : MetaM (Option (Expr × (Expr → Expr))) := do
  let word ← withReducible <| whnfR type
  let uint := mkConst ``Domain.uint
  if word.isAppOfArity ``IntN 1 then
    let n := word.appArg!
    return some (mkApp3 (mkConst ``Word256.mk) uint (mkApp2 (mkConst ``IntN.val) n v) (mkApp2 (mkConst ``IntN.bound) n v),
      fun w => mkApp3 (mkConst ``IntN.mk) n (mkApp2 (mkConst ``Word256.val) uint w) (mkApp2 (mkConst ``Word256.bound) uint w))
  unless word.isAppOfArity ``Word256 1 do return none
  let d := word.appArg!
  if d == uint then return some (v,id)
  let turn (a b v : Expr) := mkApp3 (mkConst ``Word256.mk) b (mkApp2 (mkConst ``Word256.val) a v) (mkApp2 (mkConst ``Word256.bound) a v)
  return some (turn d uint v,turn uint d)

initialize registerTraceClass `Tarn.reader

/-- What normalizing one method took, for `trace.Tarn.reader`. -/
private structure Effort where
  steps : Nat := 0
  /-- Words that may have a name and were written out at each use all the
      same: the rest of the method has no type without their value. -/
  lost : Array Name := #[]
  /-- Whether the method was read once more without joins. -/
  again : Bool := false

/-- `let x := v; b` in an action as `kept v >>= fun x => b`, if `x` is a word
    that may get a name, and why. Another word than a U256 goes through one.
    None leaves the `let` to simp, which writes it out. -/
private def keeps (effort : IO.Ref Effort) (e : Expr) : MetaM (Option (Expr × Expr)) := withDefault do
  let .letE n type v b _ := e | return none
  if !b.hasLooseBVar 0 || isPlain v || type.isForall then return none
  let some (put,get) ← asUint type v | return none
  let u := mkApp (mkConst ``Word256) (mkConst ``Domain.uint)
  withLocalDeclD n u fun w => do
    let x := get w
    let body ← withProofs (b.instantiate1 x) (some (← withProofs v)) (some x)
    unless ← hasType body do
      effort.modify fun s => {s with lost := s.lost.push n.eraseMacroScopes}
      return none
    let .app m β ← inferType body | return none
    let rules := [(``Tx,``kept_tx),(``View,``kept_in_view),(``Query,``kept_in_query),(``Except,``kept_in_may),(``May,``kept_in_may),
      (``Surface.Pure,``kept_in_pure)]
    let some rule := m.getAppFn.constName?.bind (List.lookup · rules) | return none
    let h := mkApp3 (mkConst rule) β put (← mkLambdaFVars #[w] body)
    let some (_,_,to) := (← inferType h).eq? | return none
    return some (to.headBeta,h)

/-- The first of a row of lets that has a name to keep, with those before it
    filled in, as simp does with a whole row at once. `joins` also looks for
    what several paths lead to. -/
private partial def keepsIn (effort : IO.Ref Effort) (joins : IO.Ref Bool) (joining : Bool) (e : Expr) :
    MetaM (Option (Expr × Option Expr)) := do
  let .letE n type v b _ := e | return none
  if let some (e,h) ← keeps effort e then return some (e,some h)
  if joining then
    if let some e ← Joining.named.found n type v b then
      joins.set true
      return some (e,none)
  keepsIn effort joins joining (b.instantiate1 v).headBeta

/-- The U256 `x` as a number with its bound, as `Link.named` is read, and why.
    `Word256.ofNat` of a word is one only with the bound that simp finds. -/
private def spelled (x : Expr) : Simp.SimpM (Expr × Expr) := do
  let n := match x.consumeMData with
    | .app (.app (.app (.const ``Word256.mk _) _) n) _ => n.consumeMData
    | x => x
  if x.isAppOfArity ``Word256.mk 3 && !n.isAppOf ``IntN.val && !n.isAppOf ``Word256.val then return (x,← mkEqRefl x)
  let word := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) x
  let r ← Simp.simp word
  if r.expr.isAppOf ``Word256.val then return (x,← mkEqRefl x)
  let is ← mkExpectedTypeHint (← r.getProof) (← mkEq word r.expr)
  let h := mkApp3 (mkConst ``same_uint) x r.expr is
  let some (_,_,y) := (← inferType h).eq? | return (x,← mkEqRefl x)
  return (y,h)

/-- `kept v >>= fun x => b` once `b` is simplified, why, and whether that is
    simplified too: `Link.named` if `x` keeps its name, and else `b` with `v`
    in it. A word that a helper returns with `pure` gets a name likewise, where
    `Tx.pure_bind` would write it out. -/
private def settled (e : Expr) : Simp.SimpM (Option (Expr × Expr × Bool)) := do
  unless e.isAppOfArity ``Bind.bind 6 && (e.getArg! 0).isConstOf ``Tx do return none
  let (β,a,k) := (e.getArg! 3,(e.getArg! 4).consumeMData,e.appArg!)
  let .lam n type b _ := k | return none
  let returned := a.isAppOfArity ``Pure.pure 4
  unless returned || a.isAppOfArity ``kept 3 do return none
  let v := a.appArg!
  let fill := do
    if returned then return none
    return some (b.instantiate1 v,← mkEqSymm (mkApp3 (mkConst ``kept_tx) β v k),false)
  if isPlain v || timesUsed b 0 < 2 then return ← fill
  let some (put,get) ← asUint type v | return none
  let (put,is) ← spelled put
  let u := mkApp (mkConst ``Word256) (mkConst ``Domain.uint)
  let word := mkApp (mkConst ``Link.named) put
  unless returned do return some (mkAppN e.getAppFn (e.getAppArgs.set! 4 word),← mkAppM ``kept_named #[is,k],true)
  let back := mkLambda n .default u (get (.bvar 0))
  let h ← mkAppOptM ``pure_named #[type,β,v,put,back,← mkCongrArg back (← mkEqSymm is),k]
  let rest := mkLambda n .default u (b.instantiate1 (get (.bvar 0)))
  return some (← mkAppM ``Bind.bind #[word,rest],h,type == u)

/-- What reads a place in a reply. Each is made of the actions of `Calls`. -/
private def replied : Array Name := #[``dynamic,``dynamic.any,``memberType,``ReplyPlace.answer,``ReplyPlace.pointer,``ReplyPlace.elements,
  ``ReplyPlace.part,``ReplyPlace.member,``ReplyPlace.item,``ReplyPlace.uint256,``ReplyPlace.bytes32,``ReplyPlace.address,``ReplyPlace.bool,
  ``ReplyPlace.uint,``ReplyPlace.int,``ReplyPlace.wordAt]

/-- Normalize typed actions before reification. External tables supply the
    decoder equations in addition to the common source rules. The table is
    normalized with its `handlers` closed. A rule in `first` goes before one
    of `rulesABI` that also applies. Each is opened on its own where
    the table runs it, and `<name>.<handler>.same` is the proof. -/
def specializeWith (name : Name) (decls rulesABI : Array Name) (methods : Array (Name × Syntax))
    (first : Array Name) (action : Name → MetaM Unit) : CommandElabM Unit := do
  let .defnInfo info ← getConstInfo name | throwError "expected a definition"
  let most ← joinAfter
  let paused ← IO.mkRef false
  let (value,proof) ← liftTermElabM <| withCurrHeartbeats do
    let handlers := methods.map (·.1)
    let at_ (h : Name) := (methods.find? (·.1 == h)).map (·.2)
    -- The table names every handler, and is no root of its own.
    let env ← getEnv
    let roots := (if handlers.isEmpty && decls.isEmpty then #[name] else if handlers.isEmpty then decls else handlers).filter fun n => (env.getModuleIdxFor? n).isNone
    let decls := decls ++ (← helpers roots at_).filter (!handlers.contains ·)
    let mut rules : SimpTheorems := {}
    for n in first.push ``Link.bool_slt do rules ← rules.addConst n (prio := 1100)
    -- A lifted entry needs the whole StdDo action and its array types
    -- intact until FromPure has proved its loop and memory equations.
    let lifted := handlers.isEmpty && rulesABI.contains ``FromPure.start
    let viewRules := if lifted then #[] else #[
        ``Link.prefix_lift,``Link.words_lift,``Link.array_lift,``Link.use_projected,``Link.probe_again,
        ``View.slice_hash,``View.run_may,``View.lift_may,``View.run_add,``View.run_sub,
        ``View.run_mul,``View.run_div,``View.run_mod,``View.run_bind_pure,``View.run_bind,
        ``View.run_action,``View.run_pure,``View.run_throw,``View.run_if,``View.run_then,
        ``View.run_else,``View.load_u256,``View.run_lift,``View.lift_if,``View.lift_throw,
        ``View.call_size,``View.call_value,``View.load_word,``View.load_byte,``View.load_bytes32,``View.load_scalar,``View.packed,
        ``View.wordParts,``View.addressParts,``View.power,``View.flag_decide,``View.lift_range,
        ``readNats,``writeNats,``natSize]
    for n in rulesABI ++ viewRules ++ #[``errorWords,``not_flag,``throw_bind,``view_throw,``kept_view,``kept_query,``kept_may,``kept_pure,``zero_word,``zero_addr,``zero_fits,``no_bytes,``no_tail,``flag_word,``flag_nat,``addr_word,``small_word,``hash_word,``field_word,``of_word,``with_word,
        ``View.lift_pure,``View.lift_bind,``View.lift_word,``View.lift_size,``View.lift_value,
        ``View.need_eq,``View.slot_eq,``View.arg_eq,``View.caller_eq,``View.address_eq,``View.map_eq,
        ``View.bind_eq,``View.pure_eq,``View.lift_eq,
        ``View.origin_eq,``View.gasprice_eq,``View.blockhash_eq,``View.coinbase_eq,
        ``View.timestamp_eq,``View.number_eq,``View.prevrandao_eq,``View.gaslimit_eq,
        ``View.chainid_eq,``View.selfbalance_eq,``View.basefee_eq,``View.blobbasefee_eq,``View.immutable_eq,``View.blobhash_eq,
        ``Query.bind_eq,``Query.pure_eq,``Query.lift_eq,``Query.throw_eq,``Query.table_eq,``Query.req_eq,``Query.word_eq,
        ``Query.size_eq,``Query.value_eq,``Query.view_eq,``Query.static_eq,``Query.codeSize_eq,
        ``Query.hash_eq,``Query.gas_eq,``Query.balance_eq,``Query.codeHash_eq,``Query.codeWords_eq,
        ``Query.replySize_eq,``Query.replyWord_eq,``Query.bubble_eq,``Query.succeed_eq,
        ``Link.call_eq,``Link.callcode_eq,``Link.delegate_eq,``Link.static_eq,``Link.succeed_eq,``Link.bubble_eq,``Link.abort_eq,``Link.abort_bind,``Link.abort_req,``Link.panic_req,``Link.destroy_eq,``Link.create_eq,``Link.installed_eq,``Link.wide,
        ``Link.may_viewed,``Link.may_asked,``Link.may_bind,``Link.may_pure,``Link.may_throw,``Link.may_split,
        ``Link.add_checked,``Link.sub_checked,``Link.mul_checked,``Link.div_checked,``Link.mod_checked,
        ``Link.word_lt,``Link.word_le,``Link.word_eq,``Link.word_ne,``Link.word_beq,``Link.word_bne,
        ``Link.word_and,``Link.word_or,``Link.word_xor,``Link.word_shl,``Link.word_shr,``Link.word_shl_nat,``Link.word_shr_nat,
        ``Link.bool_eq,``Link.bool_ne,``Link.bool_lt,``Link.bool_le,``Link.bool_not,``Link.bool_and,``Link.bool_or,
        ``Link.flag_neg,``Link.flag_both,``Link.flag_either,``Link.word_ite,``Link.int_ite,``Link.addr_ite,``Link.flag_ite,``Link.flag_if,
        ``Link.flag_beq,``Link.flag_bne,``Link.flag_held,
        -- A flag that is decided, on its own or in a larger test.
        ``Link.req_on,``Link.req_off,``decide_true,``decide_false,``Bool.not_true,``Bool.not_false,
        ``Bool.true_and,``Bool.and_true,``Bool.false_and,``Bool.and_false,``Bool.true_or,``Bool.or_true,``Bool.false_or,``Bool.or_false,
        ``not_true_eq_false,``not_false_eq_true,``true_and,``and_true,``false_and,``and_false,``true_or,``or_true,``false_or,``or_false,
        ``Link.int_lt,``Link.int_le,``Link.int_eq,``Link.int_ne,``Link.int_beq,``Link.int_bne,``Link.int_ofWord,``Link.int_sar,``Link.int_field,
        ``Link.addr_lt,``Link.addr_le,``Link.addr_eq,``Link.addr_ne,``Link.addr_beq,``Link.addr_bne,``Link.nat_beq,``Link.nat_bne,
        ``decide_eq_true_eq,``Link.range,``Link.settled,``Link.stopped,``Link.ended_on,``Link.ended_out,
        ``Link.leave_via,``Link.same_put,``Link.same_get,``Link.word_put,``Link.word_get,``Link.int_put,``Link.int_get,
        ``Link.bytes_eq,``Link.only_put,``Link.only_get,``Link.first_put,``Link.first_get,``Link.final_put,``Link.final_get,``Link.behind_put,``Link.behind_get,
        ``Link.before_put,``Link.before_get,
        ``Link.get_eq,``Link.set_eq,``Link.get_may,``Link.set_may,``Link.cells_eq,
        ``Link.addr_put,``Link.addr_get,``Link.flag_put,``Link.flag_get,``Link.pair_put,``Link.pair_get,
        ``Link.split,``Link.view_split,``Link.query_split,
        ``List.cons_append,``List.nil_append,``List.length_cons,``List.length_nil,
        ``Tx.bind_assoc,``Tx.pure_bind,``eq_self,``ite_true,``ite_false,``Bool.false_eq_true] do
      rules ← rules.addConst n
    -- Normalize the control structure of a lifted pure program before
    -- expanding scalar helpers. Expanding them under each intermediate
    -- bind repeatedly simplifies the same arithmetic with fresh binders.
    let rec scalar (t : Expr) : Bool :=
      if let .forallE _ a b _ := t then a.isConstOf ``Nat && scalar b else t.isConstOf ``Nat
    let localDefs := decls.foldl NameSet.insert {}
    -- The dispatcher also supplies ABI decoder definitions. Those
    -- participate in simplification, outside the source call graph.
    let candidates := decls.filter fun n => (env.getModuleIdxFor? n).all fun i =>
      env.header.moduleNames[i.toNat]!.getRoot != `Tarn
    -- A word signature alone does not imply a scalar graph. A helper
    -- that reads a constant table needs the caller's ordered ROM check,
    -- including when another helper hides the read.
    let scalarBody (root : Name) : Bool := Id.run do
      let mut pending := [root]
      let mut seen : NameSet := {}
      while let n :: rest := pending do
        pending := rest
        if seen.contains n then continue
        seen := seen.insert n
        let some info := env.find? n | continue
        for c in info.value!.getUsedConstants do
          if [``GetElem?.getElem!,``GetElem.getElem,``Surface.StdDo.uncheckedRead].contains c then return false
          if localDefs.contains c then pending := c :: pending
      return true
    let valueHelpers ← candidates.filterM fun n => do
      return (← valueHelper (← getConstInfo n)) && scalarBody n
    let procedures := valueHelpers ++ (← candidates.filterM fun n => do actionHelper (← getConstInfo n))
    let decls := decls.filter (!procedures.contains ·)
    let (delayed,decls) := decls.partition fun n =>
      rulesABI.contains ``FromPure.start && (env.find? n).any fun info => info.type.isForall && scalar info.type
    for n in (accessors.getState (← getEnv)) ++ decls ++ replied ++
        #[``Tx.tryCall,``Tx.tryCreate,``Tx.forward,``Link.product,``Link.quotient,``Link.remainder,``CallArray.item,``CallArray.slice,``CallArray.wordAt,``Element.read,``instElementU256,``instElementBytes32,``instElementAddress,``signExtend] ++ casts do
      rules ← rules.addDeclToUnfold n
    let config : Simp.Config := {implicitDefEqProofs := delayed.isEmpty, maxSteps := if delayed.isEmpty then 1000000 else 6000000}
    let closed ← Simp.mkContext config (simpTheorems := #[rules])
    let mut full := rules
    for n in delayed do full ← full.addDeclToUnfold n
    let scalarCtx ← Simp.mkContext config (simpTheorems := #[full])
    let defaultMethods := Simp.mkDefaultMethodsCore #[]
    let base : Simp.Methods := {defaultMethods with pre := fun e => do
      if let some r ← closedAction e then return .visit r
      defaultMethods.pre e}
    let effort ← IO.mkRef ({} : Effort)
    let links ← IO.mkRef ({} : NameMap (Name × Bool))
    let views ← IO.mkRef ({} : NameMap Name)
    let post (e : Expr) : Simp.SimpM Simp.Step := do
      if !lifted && e.isAppOfArity ``View.toTx 2 && e.appArg!.isAppOfArity ``liftM 5 then
        let x := e.appArg!.appArg!.consumeMData
        if let some site := (← views.get).find? (x.getAppFn.constName?.getD .anonymous) then
          let proof := mkAppN (mkConst site) x.getAppArgs
          return .done {expr := (← inferType proof).appArg!,proof? := some proof}
      let valueCall := !valueHelpers.isEmpty && valueHelpers.contains (e.getAppFn.constName?.getD .anonymous)
      if !procedures.isEmpty && (valueCall || !lifted || e.isAppOfArity ``FromPure.action 2 ||
          (e.isAppOfArity ``View.toTx 2 && e.appArg!.isAppOfArity ``liftM 5)) then
        let call := (if valueCall || !lifted then e else if e.isAppOf ``View.toTx then e.appArg!.appArg! else e.appArg!).consumeMData
        if let some (h,atCaller) := (← links.get).find? (call.getAppFn.constName?.getD .anonymous) then
          unless (← getConstInfo h).type.getNumHeadForalls == call.getAppNumArgs do return .continue
          let site := h.getPrefix ++ `call_eq
          let called := lifted && !valueCall && !atCaller && (← getEnv).contains site
          let proof := mkAppN (mkConst (if called then site else h)) call.getAppArgs
          let some (_,_,rhs) := (← inferType proof).eq? | throwError "expected a procedure equation"
          if valueCall || called || (lifted && !atCaller && (actionCall? (← getEnv) rhs).isSome) ||
              (← views.get).contains (h.getPrefix ++ `body) then return .done {expr := rhs, proof? := some proof}
          return .visit {expr := (← delta? rhs).getD rhs, proof? := some proof}
      let steps := (← get).numSteps
      -- Bound retention of terms from unrelated turns of a large program.
      if steps / 180000 > (← effort.get).steps / 180000 then
        modify fun s => {s with cache := {}, dsimpCache := {}}
        Meta.resetCache
      effort.modify ({· with steps})
      if let some (e,h,done) ← settled e then
        let r : Simp.Result := {expr := e,proof? := some h}
        return if done then .done r else .visit r
      if e.isAppOfArity ``FromPure.action 2 && e.appArg!.isAppOfArity ``_root_.ite 5 then
        let h := mkAppN (mkConst ``FromPure.branch) (e.appArg!.getAppArgs.set! 0 e.appFn!.appArg!)
        if let some (_,_,rhs) := (← inferType h).eq? then return .visit {expr := rhs,proof? := some h}
      if e.isAppOfArity ``FromPure.contextual 2 then
        -- Keep an explicit proof for a closed action. Reducing it
        -- against the contextual wrapper can otherwise execute its
        -- complete body at a literal trip count in the kernel.
        if e.appArg!.isLambda && !e.appArg!.bindingBody!.hasLooseBVar 0 then
          let x := e.appArg!.bindingBody!.lowerLooseBVars 1 1
          let h := mkApp2 (mkConst ``FromPure.noCall) e.appFn!.appArg! x
          return .visit {expr := x, proof? := some h}
        if let some r ← FromPure.contextualRead e true then return .visit r
        let step ← base.post e
        if let .visit _ := step then return step
        if let some r ← FromPure.contextualRead e then return .visit r
        return step
      if let some r ← FromPure.shiftedRange e then return .visit r
      if let some r ← FromPure.shortSlice e then return .visit r
      if !lifted && e.isAppOfArity ``Surface.StdDo.run 2 then
        let x := e.appArg!.consumeMData
        if x.isAppOfArity ``Bind.bind 6 && (x.getArg! 0).isConstOf ``Surface.StdDo.Action then
          let h := mkApp4 (mkConst ``View.run_bind) (x.getArg! 2) (x.getArg! 3) (x.getArg! 4) x.appArg!
          return .visit {expr := (← inferType h).appArg!, proof? := some h}
        if x.isAppOfArity ``_root_.ite 5 then
          let h := mkAppN (mkConst ``View.run_if) (x.getAppArgs.set! 0 (e.getArg! 0))
          return .visit {expr := (← inferType h).appArg!, proof? := some h}
      if e.isAppOfArity ``boolWord 1 then
        let b := e.appArg!
        if b.isAppOfArity ``Decidable.decide 2 then
          let p := b.getArg! 0
          if p.isAppOfArity ``Eq 3 then
            if (p.getArg! 0).isConstOf ``Nat then
              let h := mkApp3 (mkConst ``Link.bool_eq) (p.getArg! 1) p.appArg! b.appArg!
              return .visit {expr := (← inferType h).appArg!, proof? := some h}
            if (p.getArg! 0).isConstOf ``Bool && p.appArg!.isConstOf ``Bool.true then
              let h := mkApp2 (mkConst ``View.flag_decide) (p.getArg! 1) b.appArg!
              return .visit {expr := (← inferType h).appArg!, proof? := some h}
      if let some r ← folded e then return .visit r
      if let some r ← compared e then return .visit r
      if let some r ← arithmetic e then return .visit r
      if !lifted then
        if let some r ← natTable e then return .visit r
      if let some r ← tabled e then return .visit r
      if let some r ← signed e then return .visit r
      if let some r ← message e then return .visit r
      if !lifted && e.isAppOfArity ``Tarn.choose 3 then
        let h := mkAppN (mkConst ``chooseZero) e.getAppArgs
        return .visit {expr := (← inferType h).appArg!,proof? := some h}
      if !lifted && e.isAppOfArity ``Bind.bind 6 && (e.getArg! 0).isConstOf ``Tx && (e.getArg! 4).isAppOf ``Core.callWord then
        let selected ← withLocalDeclD `word (mkConst ``Nat) fun word => do
          return ((e.appArg!.beta #[word]).find? fun x =>
            x.isAppOfArity ``_root_.ite 5 && (x.getArg! 0).isConstOf ``Nat &&
              ((x.getArg! 3) == word || x.appArg! == word)).isSome
        if selected then
          let h := mkApp3 (mkConst ``boundedRead) (e.getArg! 3) (e.getArg! 4).appArg! e.appArg!
          return .visit {expr := (← inferType h).appArg!,proof? := some h}
      if let some r ← chosen lifted e then return .visit r
      if let some r ← flagTests e then return .visit r
      if let some r ← picked e then return .visit r
      if let some r ← leaves e (rulesABI.contains ``FromPure.start) then return .visit r
      if !lifted && (e.isAppOfArity ``Link.loop 5 || e.isAppOfArity ``Link.filled 5) then
        -- Tuple fields have Nat type until the call is projected. Narrow
        -- the turn after its local equation has exposed their bounds.
        let env ← getEnv
        let pending := !(← views.get).isEmpty && (e.find? fun t => (actionCall? env t).isSome).isSome
        unless pending do
          if let some r ← narrowLoop e then return .visit r
      if let some r ← recoded e then return .visit r
      if let some (t,h) ← retested e then return .visit {expr := t,proof? := some h}
      base.post e
    -- The traversal that finds helpers can encounter the same callee
    -- through different parents. Link leaves first even for a diamond.
    -- Traverse ordinary wrappers too. A constructor projection may
    -- reveal a word call only after the wrapper has been unfolded.
    let dependencies (root : Name) : Array Name := Id.run do
      let mut todo := [root]
      let mut seen : NameSet := {}
      let mut deps := #[]
      while !todo.isEmpty do
        let n := todo.head!
        todo := todo.tail!
        if seen.contains n then continue
        seen := seen.insert n
        let some info := env.find? n | continue
        for c in info.value!.getUsedConstants do
          if procedures.contains c then deps := deps.push c
          else if localDefs.contains c then todo := c :: todo
      return deps
    let repeated := if lifted && !procedures.isEmpty then repeatedHelpers env name localDefs else {}
    let mut heldId := 0
    let mut pending := procedures.toList.map fun n => (n, dependencies n)
    while !pending.isEmpty do
      let ready := (← links.get)
      let (leaves,rest) := pending.partition fun (_,deps) => deps.all ready.contains
      if leaves.isEmpty then throwError "recursive action helpers {pending}"
      for (helper,_) in leaves do
        -- Arithmetic decisions belong to the helper. A later pass over
        -- the caller could otherwise branch on a decision found only in
        -- a dependent bound, leaving its value inside the named body.
        let bodyPost (e : Expr) : Simp.SimpM Simp.Step := do
          if valueHelpers.contains helper then
            if let some r ← maskChoice e then return .done r
          post e
        -- Array handoffs stay named through the caller scalar pass.
        -- Expose ROM and other delayed reads in the owning procedure.
        let own := lifted && arrayInterface (← getConstInfo helper).type
        let hold := own && repeated.contains helper
        let link ← linkHelper name helper lifted (if own then scalarCtx else closed) {base with post := bodyPost}
          (if hold then some (heldId,substantial) else none)
        if (← getEnv).contains (link.getPrefix ++ `heldId) then heldId := heldId + 1
        let mut atCaller := false
        if !valueHelpers.contains helper then
          if lifted then
            -- A symbolic action can lack a bound supplied by the caller.
            -- Open its checked equation at the actual arguments, even for
            -- an array handoff, before trying to reify the action.
            let body ← getConstInfo (link.getPrefix ++ `body)
            atCaller := (body.value!.find? (·.isAppOfArity ``FromPure.action 2)).isSome
            unless atCaller do action link.getPrefix
          else
            let n := link.getPrefix ++ `view
            linkView link.getPrefix closed {base with post}
            if (← getEnv).contains (n ++ `link0) then action n
            if (← getEnv).contains (n ++ `call_eq) then
              views.modify (·.insert (link.getPrefix ++ `body) (n ++ `call_eq))
        links.modify (·.insert helper (link,atCaller))
      pending := rest
    -- The same with joins, and whether there was one to make.
    let met ← IO.mkRef false
    let early ← IO.mkRef false
    let named (joining : Bool) (e : Expr) : Simp.SimpM Simp.Step := do
      let some (e,proof?) ← keepsIn effort met joining e | base.pre e
      return .visit {expr := e,proof?}
    let joining (e : Expr) : Simp.SimpM Simp.Step := do
      if let some r ← leaves e (rulesABI.contains ``FromPure.start) then return .visit r
      -- `Link.range` where a loop starts from an argument as the table has
      -- it, whose type is a word only once unfolded. The table's own pass
      -- comes to it too late.
      if e.isAppOfArity ``Bind.bind 6 && (e.getArg! 4).isAppOfArity ``ForIn.forIn 8 then
        let range := (e.getArg! 4).getArg! 5
        let other := (← inferType ((e.getArg! 4).getArg! 6)) != (e.getArg! 4).getArg! 4
        if other && range.isAppOfArity ``Std.Legacy.Range.mk 4 && (range.getArg! 0).nat? == some 0 && (range.getArg! 2).nat? == some 1 &&
            (← Joining.isEntry (← inferType e)) then
          let h := mkAppN (mkConst ``Link.range) #[(e.getArg! 4).getArg! 4,range.getArg! 1,range.appArg!,
            (e.getArg! 4).getArg! 6,(e.getArg! 4).appArg!,e.appArg!]
          let some (_,_,to) := (← inferType h).eq? | throwError "expected an equation"
          early.set true
          return .visit {expr := to.headBeta,proof? := some h}
      if e.isAppOfArity ``Bind.bind 6 && Joining.forks (e.getArg! 4) then
        if let some (t,h) ← retested e then return .visit {expr := t,proof? := some h}
        met.set true
        if let some (e,h) ← Joining.spreads e then return .visit {expr := e,proof? := some h}
        unless ← Joining.isEntry (← inferType e) do return .continue
      if let some (e,h) ← Joining.settles lane? e then return .visit {expr := e,proof? := h}
      post e
    -- As one path after another where that repeats little.
    let run (method : Name) (e : Expr) (ctx : Simp.Context) : MetaM Simp.Result := do
      let stage := stage name lifted
      let control : MetaM Simp.Result := do
          met.set false
          early.set false
          effort.set {}
          let (r,_) ← Simp.main e ctx (methods := {base with pre := named true, post := joining})
          let (some_,early) := (← met.get,← early.get)
          let r ← if some_ && (r.expr.find? (·.isAppOf ``Array.replicate)).isNone && Joining.copied r.expr > most || !some_ && !early then pure r else
            effort.set {again := true}
            pure (← Simp.main e ctx (methods := {base with pre := named false, post})).1
          let r ← if lifted then projectRegion name #[] (mkConst name) r ctx {base with post}
            else if (← views.get).isEmpty then pure r
            else do
              let xs := (← getLCtx).sortFVarsByContextOrder (← (collectFVars {} e).addDependencies).fvarSet.toList.toArray
              let site := name ++ method
              projectRegion site (xs.map mkFVar) e r ctx {base with post}
          let r ← stage `control e r
          if delayed.isEmpty then pure r else do
            let (t,_) ← Simp.main r.expr scalarCtx (methods := {base with post})
            r.mkEqTrans (← stage `scalar r.expr t)
      let cells (r : Simp.Result) : MetaM Simp.Result := do
      -- Allocate before the first use, including the bounds check that
      -- precedes a read or write. Subsequent uses share the same table.
        if !(r.expr.find? (·.isAppOf ``Array.replicate)).isSome then return r
        if lifted then
          let t ← withCurrHeartbeats <| allocateCells r.expr config
          return ← r.mkEqTrans (← stage `cells r.expr t)
        let pre (e : Expr) : Simp.SimpM Simp.Step := do
          if let some r ← cellAction e then return .visit r
          if let some r ← replicated e then return .visit r
          return .continue
        let clean ← Meta.transform (← plainTests r.expr) (post := fun t => do
          if t.isAppOfArity ``_root_.ite 5 then
            let p := t.getArg! 1
            if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool then
              return .done (mkAppN t.getAppFn (t.getAppArgs.set! 2 (← synthInstance (mkApp (mkConst ``Decidable) p))))
            if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Nat then
              return .done (mkAppN t.getAppFn (t.getAppArgs.set! 2 (mkApp2 (mkConst ``instDecidableEqNat) (p.getArg! 1) p.appArg!)))
          if t.isAppOfArity ``Decidable.decide 2 then
            let p := t.getArg! 0
            if [``Eq,``LT.lt,``LE.le,``Ne,``GT.gt,``GE.ge].any p.isAppOf && (p.getArg! 0).isConstOf ``Nat then
              return .done (mkApp2 t.getAppFn p (← synthInstance (mkApp (mkConst ``Decidable) p)))
          if t.isAppOfArity ``Word256.mk 3 then
            if let some h ← carryBound (t.getArg! 1) then return .done (.app t.appFn! h)
          return .done t)
        let first ← hoist (← unused (name ++ `words)) (← mkEq e clean) (← r.getProof)
        let (t,_) ← Simp.main clean (← Simp.mkContext config) (methods := {base with pre})
        let last ← hoist (← unused (name ++ `arrays)) (← mkEq clean t.expr) (← t.getProof)
        pure ({expr := t.expr,proof? := some (← mkEqTrans first last)} : Simp.Result)
      stagePasses name lifted paused control cells fun r => do
        if ← isTracingEnabledFor `Tarn.reader then
          let s ← effort.get
          let nodes ← (ShareCommon.shareCommon' r.expr).numObjs
          let lost := if s.lost.isEmpty then m!"" else m!", lets written out: {s.lost.size} {s.lost.toList.eraseDups}"
          trace[Tarn.reader] "{method}: {s.steps} steps, {nodes} nodes{if s.again then ", read again without joins" else ""}{lost}"
        return r
    if handlers.isEmpty then
      let r ← run name info.value closed
      if ← paused.get then return (r.expr,← r.getProof)
      return (← plainTests r.expr,← r.getProof)
    for n in handlers do rules ← rules.addDeclToUnfold n
    let opened ← Simp.mkContext config (simpTheorems := #[rules])
    let blamed {α : Type} (h : Name) (x : MetaM α) : MetaM α := try x catch e =>
      match at_ h with
      | some s => throwErrorAt s e.toMessageData
      | none => throw e
    -- The arms that were opened. The table's rules take one argument of a
    -- method after another, and each time simp goes through all below it. So
    -- they see `?arm xs`, with the variables of the arm, for what it opens to.
    let (outer,insts) := (← getLCtx,← getLocalInstances)
    let arms ← IO.mkRef (#[] : Array (Expr × Name × Expr))
    let arm (e : Expr) : Simp.SimpM Simp.Step := do
      let some h := handlerOf handlers e | return .continue
      let r ← blamed h (run h e opened)
      let value ← plainTests r.expr
      let base := name ++ Name.mkSimple h.getString! ++ `same
      -- `specialized.same` is the whole table's.
      let own ← if base == name ++ `specialized ++ `same then unused base else free base
      let is ← hoist own (← mkEq e value) (← r.getProof)
      let xs := (← (collectFVars {} (← instantiateMVars value)).addDependencies).fvarSet.toList.toArray.filter (!outer.contains ·)
      let xs := (← getLCtx).sortFVarsByContextOrder xs |>.map mkFVar
      let whole ← mkLambdaFVars xs value
      let type ← inferType whole
      let hole ← withLCtx outer insts <| mkFreshExprMVar type .syntheticOpaque
      arms.modify (·.push (hole,h,whole))
      let e' := mkAppN hole xs
      return .done {expr := e',proof? := some (← mkExpectedTypeHint is (← mkEq e e'))}
    -- An arm is taken as the table's rules leave it, before its arguments
    -- are rewritten: what is read is then what one pass over all gives.
    let pre (e : Expr) : Simp.SimpM Simp.Step := do
      match ← arm e with
      | .continue none => base.pre e
      | step => return step
    let (r,_) ← Simp.main info.value closed (methods := {base with pre, post})
    -- Then each arm once with the arguments that the table gives it, and a
    -- count of steps of its own.
    let arms ← arms.get
    let given (e : Expr) : Simp.SimpM Simp.Step := do
      let some (_,h,whole) := arms.find? (·.1 == e.getAppFn) | return .continue
      let (r,_) ← blamed h (Simp.main (whole.beta e.getAppArgs) closed (methods := {base with post}))
      return .done {expr := r.expr,proof? := some (← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr))}
    let fill (e : Expr) : Simp.SimpM Simp.Step := do
      match ← given e with
      | .continue none => base.pre e
      | step => return step
    let (filled,_) ← Simp.main r.expr closed (methods := {base with pre := fill, post})
    let r ← r.mkEqTrans filled
    for (hole,_,whole) in arms do hole.mvarId!.assign whole
    return (← plainTests (← instantiateMVars r.expr),← instantiateMVars (← r.getProof))
  if ← stagePaused name paused then return
  let (value,proof) ← if !(value.find? fun t => t.isAppOfArity ``Link.loop 5 && ((t.getArg! 3).find? (·.isAppOf ``wmul)).isSome).isSome then pure (value,proof) else
    liftTermElabM <| withCurrHeartbeats do
      let pre (e : Expr) : Simp.SimpM Simp.Step := do
        if let some r ← addressTurn e then return .done r
        return .continue
      let (r,_) ← Simp.main value (← Simp.mkContext {zeta := false, iota := false}) (methods := {pre})
      return (r.expr,← mkEqTrans proof (← r.getProof))
  -- Once all method arguments are in place, try a definitionally equal
  -- straight body. The kernel checks the same equation against the result.
  let value ← if !(value.find? (·.isAppOf ``Link.loop)).isSome then pure value else
    liftTermElabM <| withCurrHeartbeats <| Meta.transform value (pre := fun e => do
      if let some flat ← fixedTurns e then return .done flat
      return .continue)
  -- In arithmetic loops, combine adjacent checks only when both
  -- failures have identical bytes. Never move a test across an effect.
  let chain := value.find? fun t => t.isAppOfArity ``Link.loop 5 &&
    ((t.getArg! 3).find? (·.isAppOf ``Surface.Checked.add)).isSome
  let (value,proof) ← if chain.isNone then pure (value,proof) else liftTermElabM do
    let mut rules : SimpTheorems := {}
    for n in [``sumGuard,``diffGuard,``sameFailure,``useNamed] do rules ← rules.addConst n
    let ctx ← Simp.mkContext {zeta := false, iota := false, maxSteps := 1000000} (simpTheorems := #[rules])
    let (w,_) ← Simp.main value ctx
    return (w.expr,← mkEqTrans proof (← w.getProof))
  -- Finish the case split only once the decoder has supplied the arguments.
  -- Projection redexes and old Decidable instances can hide another use of
  -- exactly the same word in a dependent term.
  let (value,proof) ← if !(value.find? (·.isAppOf ``decision)).isSome then pure (value,proof) else liftTermElabM do
    -- Simp can rebuild dependent arguments. Normalize the instances
    -- after folding masks, immediately before substituting tuple slots.
    let mut rules : SimpTheorems := {}
    for n in [``mulZero,``xorZero,``zeroXor] do rules ← rules.addConst n
    let before (e : Expr) : Simp.SimpM Simp.Step := do
      if let some r ← foldMask e then return .done r
      return .continue
    let ctx ← Simp.mkContext {zeta := false, iota := false, maxSteps := 1000000} (simpTheorems := #[rules])
    let (w,_) ← Simp.main value ctx (methods := {pre := before})
    let value := w.expr
    let proof ← mkEqTrans proof (← w.getProof)
    let bodies := wordBodies.getState (← getEnv)
    let value ← Meta.transform value (post := fun e => do
      if e.isAppOfArity ``_root_.ite 5 then
        let p := e.getArg! 1
        if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool then
          let i := mkApp2 (mkConst ``instDecidableEqBool) (p.getArg! 1) p.appArg!
          return .done (mkAppN e.getAppFn (e.getAppArgs.set! 2 i))
      if e.isAppOfArity ``Decidable.decide 2 then
        let p := e.getArg! 0
        if [``Eq,``LT.lt,``LE.le,``Ne,``GT.gt,``GE.ge].any p.isAppOf && (p.getArg! 0).isConstOf ``Nat then
          return .done (mkApp2 e.getAppFn p (← synthInstance (mkApp (mkConst ``Decidable) p)))
      if e.isApp && (← getProjectionFnInfo? (e.getAppFn.constName?.getD .anonymous)).any (!·.fromClass) then
        if let some u ← unfoldDefinition? e then
          -- A projection of a symbolic helper result is already a
          -- scalar. Keep the call when folding projections of records.
          if let some x ← withCanUnfoldPred (fun _ d => pure (!bodies.contains d.name)) (reduceProj? u) then
            return .done x
      return .done e)
    if (value.find? (·.isAppOf ``Link.poke)).isSome then
      let mask (e : Expr) : Simp.SimpM Simp.Step := do
        unless e.isAppOfArity ``decision 3 do return .continue
        let some r ← maskChoice e | throwError "cannot mask an unbounded choice {e}"
        return .done r
      let (r,_) ← Simp.main value (← Simp.mkContext {zeta := false, iota := false, maxSteps := 1000000}) (methods := {post := mask})
      return (r.expr,← mkEqTrans proof (← r.getProof))
    let pre (e : Expr) : Simp.SimpM Simp.Step := do
      if let some r ← choiceAction e then return .visit r
      return .continue
    let (r,_) ← Simp.main value (← Simp.mkContext {zeta := false, iota := false, maxSteps := 1000000}) (methods := {pre})
    return (r.expr,← mkEqTrans proof (← r.getProof))
  let spec := name ++ `specialized
  liftCoreM <| withCurrHeartbeats <| addDecl (.defnDecl {info with name := spec, value})
  liftTermElabM <| withCurrHeartbeats <| Read.checkEquation (spec ++ `same) (mkConst name) (mkConst spec) proof

end Tarn.Read
