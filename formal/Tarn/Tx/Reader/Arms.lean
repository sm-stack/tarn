import Tarn.Tx.Reader.Bytes

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-! ### A revert with no data

The graph has it as what a guard does where its test fails. So a source that
ends in one elsewhere is read as the guard that does the same, and linked by
one of these. -/

/-- Whether `e` is `throw []`, whatever would follow it. -/
private partial def refuses (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Bind.bind 6 then refuses (e.getArg! 4)
  else (e.isAppOf ``throw || e.isAppOf ``MonadExceptOf.throw) && e.appArg!.consumeMData.isAppOf ``List.nil

theorem turned {p q : Prop} [Decidable p] [Decidable q] (is : q ↔ ¬ p) {a b : Link.Entry} (no : a = throw [])
    {cd : TxCall} {s : Own} {r : Run} (h : (if q then b else throw []) cd s = r) : (if p then a else b) cd s = r := by
  subst no
  rw [← h]
  by_cases ok : p
  · rw [ite_eq_left ok,ite_eq_right fun z => is.mp z ok]
  · rw [ite_eq_right ok,ite_eq_left (is.mpr ok)]

private theorem refused {cd : TxCall} {s : Own} {r : Run}
    (h : (if 1 = 0 then pure [] else throw [] : Link.Entry) cd s = r) : (throw [] : Link.Entry) cd s = r := h

private def flipped (b : Bool) : Decidable ((!b) = true) := inferInstance

private theorem flag_turned (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

/-- `if p then throw [] else b`, or `throw []` alone, as a guard, and the rule
    from the run of that to the run of `e`. -/
def guarding (e : Expr) : MetaM (Option (Expr × Expr)) := do
  -- Every scalar visited by the ordered reader comes here. Only a
  -- failing branch needs a new throw and its typeclass instance.
  let fails := refuses e
  unless fails || (e.isAppOfArity ``_root_.ite 5 && refuses (e.getArg! 3) && !refuses e.appArg!) do return none
  let entry := mkApp (mkConst ``Tx) (toTypeExpr (List Nat))
  let no ← mkAppOptM ``throw #[toTypeExpr (List Nat),mkConst ``Tx,none,toTypeExpr (List Nat),toExpr ([] : List Nat)]
  let nat (n : Nat) := mkNatLit n
  if fails then
    let never ← mkEq (nat 1) (nat 0)
    let none_ ← mkAppOptM ``Pure.pure #[mkConst ``Tx,none,none,toExpr ([] : List Nat)]
    return some (← mkAppOptM ``_root_.ite #[entry,never,mkApp2 (mkConst ``instDecidableEqNat) (nat 1) (nat 0),none_,no],
      mkConst ``refused)
  let p := (e.getArg! 1).consumeMData
  let (q,is) ← if let some b := isFlag? p then
      pure (← mkEq (mkApp (mkConst ``Bool.not) b) (mkConst ``Bool.true),mkApp (mkConst ``flag_turned) b)
    else if p.isAppOfArity ``Not 1 then pure (p.appArg!,← mkAppM ``Iff.symm #[← mkAppOptM ``Decidable.not_not #[p.appArg!,none]])
    else pure (mkNot p,mkApp (mkConst ``Iff.refl) (mkNot p))
  -- Reuse the decision procedure for the original test. Instance
  -- search on the expanded arithmetic can traverse an entire turn.
  let i ← if let some b := isFlag? p then pure (mkApp (mkConst ``flipped) b)
    else if p.isAppOfArity ``Not 1 then synthInstance (mkApp (mkConst ``Decidable) q)
    else pure (mkApp2 (mkConst ``instDecidableNot) p (e.getArg! 2))
  let same ← mkExpectedTypeHint (← mkEqRefl no) (← mkEq (e.getArg! 3) no)
  return some (mkApp5 (mkConst ``_root_.ite [1]) entry q i e.appArg! no,
    mkAppN (mkConst ``turned) #[p,q,e.getArg! 2,i,is,e.getArg! 3,e.appArg!,same])

/-- Stands for the end of an arm that goes on to its join, while it is read. -/
private def landed {σ : Type} (_ : σ) : Link.Entry := fun _ _ => .halts

def hashed? (a : Expr) : Option Expr :=
  if a.isAppOfArity ``View.toTx 2 && a.appArg!.consumeMData.isAppOfArity ``hashBytes 1 then some a.appArg!.consumeMData.appArg! else none

/-- The words of a loop's state whose last part is a list or two, and how
    many. -/
def listed? (type : Expr) : MetaM (Option (Expr × Nat)) := do
  let type ← whnfR type
  unless type.isAppOfArity ``Prod 2 do return none
  let list ← whnfR type.appArg!
  if list.isAppOf ``List then return some (type.getArg! 0,1)
  unless list.isAppOfArity ``Prod 2 do return none
  return if (← whnfR (list.getArg! 0)).isAppOf ``List && (← whnfR list.appArg!).isAppOf ``List then some (type.getArg! 0,2) else none

def pairOfTables (type : Expr) :=
  type.isAppOfArity ``Prod 2 && (type.getArg! 0).isAppOf ``Array && type.appArg!.isAppOf ``Array

/-- The words preceding one or two tables. -/
def tabled? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  unless type.isAppOfArity ``Prod 2 do return none
  let last ← whnfR type.appArg!
  return if last.isAppOf ``Array || pairOfTables last then some (type.getArg! 0) else none

def isEmptyTable (e : Expr) : MetaM Bool := do
  isDefEqGuarded e (toTypeEmpty)
where toTypeEmpty : Expr := mkApp (mkConst ``Array.empty [0]) (mkConst ``U256)

def partOf (a : Expr) (i : Nat) : Expr :=
  if a.isAppOfArity ``Prod.mk 4 then (a.getArg! (2+i)).consumeMData else .proj ``Prod i a

/-- The lists behind the words of `a`, a state as `listed?` says. -/
def listsOf (a : Expr) (count : Nat) : List Expr :=
  let l := partOf a 1
  if count == 2 then [partOf l 0,partOf l 1] else [l]

/-- The type of so many lists, and what has these. -/
def listType (count : Nat) : Expr :=
  let list := toTypeExpr (List Nat)
  if count == 2 then mkApp2 (mkConst ``Prod [0,0]) list list else list
def bothLists : List Expr → Expr
  | [a,b] => mkApp4 (mkConst ``Prod.mk [0,0]) (toTypeExpr (List Nat)) (toTypeExpr (List Nat)) a b
  | as => as.headD default

private theorem adds_none (ws : List Nat) : ws = ws ++ [] := (List.append_nil ws).symm
private theorem adds_more {a ws xs : List Nat} (b : List Nat) (h : a = ws ++ xs) : a ++ b = ws ++ (xs ++ b) := by
  rw [h,List.append_assoc]

/-- The list that `e` goes on with, if it is one that a loop writes. -/
private def marked? (e : Expr) : Option Expr := (unpaired e).find? isList

/-- The words that `e` has behind `list`, and why it is that, or its words alone
    where it does not start with `list`. -/
partial def added (list e : Expr) : MetaM (List Expr × Option Expr) := do
  let e := e.consumeMData
  if e == list then return ([],some (mkApp (mkConst ``adds_none) list))
  if let some (a,b) := append? e then
    let (xs,h) ← added list a
    let (ys,none) ← added list b | throwError "a turn writes its list twice"
    return (xs ++ ys,h.map fun h => mkApp5 (mkConst ``adds_more) a list (natList xs) b h)
  if e.isAppOf ``List.nil then return ([],none)
  if e.isAppOfArity ``List.cons 3 then
    let (xs,none) ← added list e.appArg! | throwError "a list that a loop writes grows at its end: `out := out ++ [x]`"
    return (e.appFn!.appArg!::xs,none)
  let e' ← whnfR e
  if e' == e then throwError "a turn adds words to the end of its list, `out := out ++ [x]`, or starts it again: `out := []`"
  added list e'

open Link in
/-- `Link.quitted` for the loop by its name. With the count of a source that
    is a number the kernel would run the turns to compare the two. -/
theorem left_early {σ : Type} [Carried σ] (cd : TxCall) (s : Own) (n : Nat) (init : σ)
    (turn : Nat → σ → (σ → Own → Run) → (σ → Own → Run) → Entry) (rest : σ → Entry)
    {B : Nat → List Nat → (List Nat → Own → Run) → Own → Run} {R : Nat → List Nat → Own → Run}
    (hb : ∀ i ys k s, turn i (Carried.make ys.tail) (fun b => k (0::Carried.words b)) (fun b => k (1::Carried.words b)) cd s = B i ys k s)
    (hr : ∀ i ys s, rest (Carried.make ys.tail) cd s = R i ys s) :
    filled n init turn rest cd s =
      DAG.iterate (fun i ys k => B i ys fun zs => cond (!Nat.beq (zs.headD 0) 0) (R i zs) (k zs)) (R n) n n
        (0::Carried.words init) s := quitted cd s n init turn rest hb hr

/-- Stands for what follows a loop, inside of it. -/
private def outside {σ : Type} (_ : σ) (_ : Own) : Run := .halts

/-- Whether a loop has a list or a table among its variables. -/
private partial def hasList (type : Expr) : MetaM Bool := do
  let type ← whnfR type
  if type.isAppOfArity ``Prod 2 then return (← hasList (type.getArg! 0)) || (← hasList type.appArg!)
  return type.isAppOf ``List || type.isAppOf ``Array

/-- Whether `e` goes on with the rest of a turn: a loop in it is in another. -/
private def enclosed (e : Expr) : MetaM Bool := do
  for x in (collectFVars {} (← instantiateMVars e)).fvarIds do
    if let .forallE _ _ to _ := (← instantiateMVars (← x.getType)) then
      if to.hasLooseBVars then continue
      if ← isDefEqGuarded to (← mkArrow (mkConst ``Own) (mkConst ``Run)) then return true
  return false

/-- Whether a turn has a `break` of its own. Those of a loop in it leave that one. -/
def breaks (turn : Expr) : Bool := (turn.findExt? fun e =>
  if e.isConstOf ``ForInStep.done then .found else if e.isAppOfArity ``ForIn.forIn 8 then .done else .visit).isSome

/-- Only top-level components are carried. A list of numbers or the
    width parameter of a signed word is not a natural-number lane. -/
partial def component (p : Expr → Bool) (ty : Expr) : Bool :=
  if ty.isAppOfArity ``Prod 2 then component p (ty.getArg! 0) || component p ty.appArg!
  else p ty

/-- A counted loop with a `break` and a list, natural numbers or an outer loop,
    in its own form: what follows it is there once, outside of its turns. The
    rest are `Link.range`'s. -/
def leaves (e : Expr) (lifted := false) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``Bind.bind 6 && (e.getArg! 4).isAppOfArity ``ForIn.forIn 8 && (← Joining.isEntry (← inferType e)) do return none
  let #[_,_,_,_,state,range,init,f] := (e.getArg! 4).getAppArgs | return none
  -- A value set only on exit belongs to the continuation, not the back edge.
  if component (·.isAppOf ``Option) state then return none
  unless breaks f do return none
  -- A captured table stays open across the turn. Keep the exit outside
  -- the loop so both ways out release the table before returning words.
  -- In a lifted action, a break can lead to the entire remaining
  -- computation. Keep a single exit even for a scalar top-level loop.
  -- Otherwise successive breaks duplicate all subsequent turns.
  unless lifted || component (·.isConstOf ``Nat) state || (← hasList state) || (← enclosed e) ||
      (← (collectFVars {} f).fvarIds.anyM fun id => do hasList (← id.getType)) do return none
  unless range.isAppOfArity ``Std.Legacy.Range.mk 4 && (range.getArg! 0).nat? == some 0 && (range.getArg! 2).nat? == some 1 do return none
  let h := mkAppN (mkConst ``Link.range_filled) #[state,range.getArg! 1,range.appArg!,init,f,e.appArg!]
  let some (_,_,to) := (← inferType h).eq? | throwError "expected an equation"
  return some {expr := to.headBeta,proof? := some h}

def noTable : String := "an element is read or written of an array that no loop made, or of a table as it was before a write. Start with `let mut t : Array U256 := #[]` and add one element in each turn, `t := t.push x`"

def txHead (e : Expr) : MetaM (Option ActionHead) := do
  let e := ((← guarding e).map (·.1)).getD e
  if [``Link.loop,``Link.filled,``Link.leave,``Link.joined,``landed].any e.isAppOf then return some (.result e)
  if e.isAppOfArity ``Link.asked 3 then return ← askHead (e.getArg! 0) (e.getArg! 1) e.appArg!
  if e.isAppOfArity ``Link.made 4 then
    return ← madeHead (e.getArg! 0) (e.getArg! 1) (e.getArg! 2) e.appArg!
  if e.isAppOf ``Tx.relay || e.isAppOf ``Tx.bubble then
    isReply e.appArg!
    return some (.result e)
  if e.isAppOfArity ``Link.abort 3 then
    let ws := #[scalarArg (e.getArg! 1)] ++ (← txWords e.appArg!)
    return some (.result (mkApp (mkConst ``Link.abort) (← mkListLit (mkConst ``Nat) ws.toList)))
  if e.isAppOfArity ``Tx.destroy 2 then
    return some (.result (mkApp2 (mkConst ``Tx.destroy) (e.getArg! 0) (scalarArg e.appArg!)))
  -- The image is no operand. The checker takes its length from the layout.
  if e.isAppOfArity ``deploy 2 then
    let ws ← txWords e.appArg!
    return some (.result (mkApp2 (mkConst ``deploy) (e.getArg! 0) (← mkListLit (mkConst ``Nat) ws.toList)))
  if e.isAppOfArity ``Tx.returnBytes 1 then return some (.result e)
  if let some b ← actionBody? ``Tx e then return some (.unfold b)
  if e.isAppOfArity ``_root_.ite 5 && (e.getArg! 0).isAppOf ``Tx then
    -- Stop before mayIf packs terminal alternatives into one result tuple.
    -- A failing final alternative is a guard on the last leaf.
    let b := e.appArg!.consumeMData
    if (b.isAppOf ``throw || b.isAppOf ``MonadExceptOf.throw) && (thrown? b).isNone then
      unless b.appArg!.consumeMData.isAppOf ``List.nil do throwError "a revert has no data, that of an error! or bytes, got {b.appArg!}"
      return some (.guard (← condition (e.getArg! 1)) (.lam `u (mkConst ``Unit) (e.getArg! 3) .default))
    return some (.result e)
  if e.isAppOf ``Pure.pure then
    let xs := e.appArg!.consumeMData
    if xs.isAppOf ``List.cons then
      return some (.result (← mkListLit (mkConst ``Nat) (← txWords xs).toList))
    return some (.result xs)
  if (thrown? e).isSome then return some (.result e)
  if e.isAppOf ``throw || e.isAppOf ``MonadExceptOf.throw then return some (.fail e.appArg!)
  unless e.isAppOfArity ``Bind.bind 6 do return none
  let a ← primitive (e.getArg! 4).consumeMData
  let k := e.appArg!.consumeMData
  let step (op : Name) (args : Array Expr := #[]) (typed := false) :=
    some (ActionHead.bind op args (if typed then taggedCont k else k))
  if a.isAppOf ``Core.req && a.appArg!.consumeMData.isAppOf ``List.nil then
    return some (.guard (← condition (← flagOf a.appFn!.appArg!).1) k)
  if a.isAppOfArity ``Link.copied 2 then
    let small ← mkAppM ``LT.lt #[scalarArg a.appArg!,mkNatLit (2^64)]
    return some (.guard small (.lam `u (mkConst ``Unit) (k.beta #[mkApp2 (mkConst ``DAG.copied) (a.getArg! 0) a.appArg!]) .default))
  if a.isAppOfArity ``Core.hashData 4 then
    return ← bytesHead 0 #[] (mkApp2 (mkConst ``DAG.copied) (a.getArg! 2) a.appArg!) k
  if let some bs := hashed? a then
    -- A list marker is the complete hash input, with no prefix or suffix.
    if isList bs then return marked DAG.bytesCount (#[0,0,0,0,1,listKind bs].map mkRawNatLit) k
    -- A hash of parts of words. No buffer opens for it.
    let some (_,_,_,cuts) ← fixedBytes? bs | return ← bytesHead 0 #[] bs k
    return marked DAG.hashCount (cuts.toArray.flatMap fun (w,start,n) => #[scalarArg w,mkRawNatLit start,mkRawNatLit n]) k
  if a.isAppOfArity ``Tx.logBytes 2 then
    let ts ← txWords (a.getArg! 0)
    unless ts.size ≤ 4 do throwError "LOG takes at most four topics"
    return ← bytesHead 1 ts a.appArg! k
  if a.isAppOf ``Core.callWord || a.isAppOf ``argument then
    let k := if a.isAppOf ``argument then taggedCont k else k
    if a.appArg!.hasExprMVar then return marked DAG.readCount #[scalarArg a.appArg!] k
    return some (.bind ``E.arg #[a.appArg!] k)
  if a.isAppOf ``Core.hashPacked || a.isAppOf ``FromPure.digestWord then
    let ps ← hashArgs a.appArg!
    unless ps.size ≤ 21 do throwError "a hash takes at most seven parts"
    return marked DAG.hashCount ps (if a.isAppOf ``FromPure.digestWord then taggedCont k else k)
  if a.isAppOfArity ``Link.probe 3 then
    forget k
    return some (← probeHead (a.getArg! 0) (a.getArg! 1) a.appArg! k)
  if a.isAppOfArity ``Tx.recover 4 then
    forget k
    return marked DAG.closedCount (#[mkRawNatLit 1] ++ a.getAppArgs.map scalarArg) k
  if a.isAppOfArity ``Tx.precompile 2 || a.isAppOfArity ``Tx.precompileSlice 3 || fullReply a then
    forget k
    let addr ← whnf (mkApp (mkConst ``Precompile.addr) (a.getArg! 0))
    let some i ← getNatValue? addr | throwError "a closed call needs a literal precompile"
    let k := if fullReply a then .lam `first (mkConst ``Nat) (k.beta #[mkConst ``DAG.latest]) .default else k
    if a.isAppOf ``Tx.precompileSlice || a.isAppOf ``Tx.precompileSliceReply then
      return marked DAG.sliceCount #[mkRawNatLit i,scalarArg (a.getArg! 1),scalarArg a.appArg!] k
    return marked DAG.closedCount (#[mkRawNatLit i] ++ (← txWords a.appArg!)) k
  if a.isAppOfArity ``Link.peek 2 then
    unless isTable (a.getArg! 0) do throwError noTable
    return marked DAG.peekCount #[(a.getArg! 0).getArg! 0,scalarArg a.appArg!] (taggedCont k)
  if a.isAppOfArity ``Link.poke 3 then
    let table := a.getArg! 0
    unless isTable table do throwError noTable
    return marked DAG.pokeCount #[table.getArg! 0,scalarArg (a.getArg! 1),scalarArg (wordAsNat a.appArg!)] (.lam `u (mkConst ``Nat) (sized (k.beta #[table])) .default)
  if a.isConstOf ``Tx.calldata then
    return step ``E.size #[] |>.map fun
      | .bind op args k => .bind op args (.lam `size (mkConst ``Nat) (k.beta #[mkApp (mkConst ``DAG.whole) (.bvar 0)]) .default)
      | h => h
  if a.isAppOfArity ``Tx.packed 4 then return some (.unfold (k.beta #[mkAppN (mkConst ``DAG.packed) a.getAppArgs]))
  if a.isAppOfArity ``Link.parameter 2 then
    let word := (a.getArg! 0).isConstOf ``U256
    let value := if word then scalarArg a.appArg! else a.appArg!
    unless value.isAppOfArity ``Link.held 4 do return none
    let #[h,s,i,x] := value.getAppArgs | return none
    return marked DAG.heldCount #[h,s,i,scalarArg x] (if word then taggedCont k else k)
  if a.isAppOfArity ``Link.named 1 then return marked DAG.namedCount #[scalarArg a.appArg!] (taggedCont k)
  if a.isConstOf ``Tx.gas then return marked DAG.lookCount #[mkRawNatLit 0] k
  for (name,kind) in [(``Tx.balance,1),(``Tx.codeSize,2),(``Tx.codeHash,3)] do
    if a.isAppOfArity name 1 then return marked DAG.lookCount #[mkRawNatLit kind,scalarArg a.appArg!] k
  if a.isAppOfArity ``Tx.blobhash 1 then return marked DAG.blobCount #[scalarArg a.appArg!] k
  if a.isAppOfArity ``FromPure.tableWord 2 then
    return marked DAG.tableCount (#[scalarArg a.appArg!] ++ (← entries (a.getArg! 0))) (taggedCont k)
  if a.isAppOfArity ``Link.entry 2 then return marked DAG.tableCount (#[scalarArg a.appArg!] ++ (← entries (a.getArg! 0))) k
  if a.isAppOfArity ``Tx.codeWords 3 then return some (← copyHead (a.getArg! 0) (a.getArg! 1) (a.getArg! 2) k)
  if a.isAppOfArity ``DAG.codeWord 1 then return marked DAG.codeWordCount #[a.appArg!] k
  if a.isAppOfArity ``Tx.replySize 1 then
    isReply a.appArg!
    -- What follows writes the bytes of the reply by this word.
    let k ← withLocalDeclD `size (mkConst ``Nat) fun n => mkLambdaFVars #[n] <| (k.beta #[n]).replace fun e =>
      if e.isAppOfArity ``replyBytes 1 && e.appArg!.consumeMData.isConstOf ``DAG.latest then
        some (mkApp2 (mkConst ``DAG.echoed) n (mkConst ``DAG.latest)) else none
    return marked DAG.replySizeCount #[] k
  if a.isAppOfArity ``Tx.replyWord 2 then
    isReply (a.getArg! 0)
    return marked DAG.replyWordCount #[scalarArg a.appArg!] (taggedCont k)
  if a.isAppOf ``Core.callSize then return step ``E.size
  if a.isAppOf ``Core.callValue then return step ``E.value
  if a.isConstOf ``Tx.received then return step ``E.value #[] true
  if a.isAppOf ``Tx.selector then return step ``Tarn.Op.shr #[a.appArg!]
  -- Effect is a pinned type. A data count no LOG has names this read.
  if a.isAppOf ``codeArg then
    return step ``Effect.log #[mkRawNatLit DAG.argCount, a.appArg!] true
  if a.isAppOfArity ``immutable 2 then
    return step ``Effect.log #[mkRawNatLit DAG.argCount, a.appArg!] true
  if a.isAppOf ``mappingKey then return step ``E.hash2 #[mkRawNatLit 0, scalarArg a.appArg!]
  if a.isAppOf ``mappingSlot then
    return step ``E.hash2 (#[scalarArg a.appArg!] ++ (← txWords a.appFn!.appArg!))
  if a.isAppOf ``Tx.origin then return step ``Effect.origin
  if a.isAppOf ``Tx.gasprice then return step ``Effect.gasprice
  if a.isAppOf ``Tx.blockhash then return step ``Effect.blockhash #[scalarArg a.appArg!]
  if a.isAppOf ``Tx.coinbase then return step ``Effect.coinbase
  if a.isAppOf ``Tx.timestamp then return step ``Effect.timestamp
  if a.isAppOf ``Tx.number then return step ``Effect.number
  if a.isAppOf ``Tx.prevrandao then return step ``Effect.prevrandao
  if a.isAppOf ``Tx.gaslimit then return step ``Effect.gaslimit
  if a.isAppOf ``Tx.chainid then return step ``Effect.chainid
  if a.isAppOf ``Tx.selfbalance then return step ``Effect.selfbalance
  if a.isAppOf ``Tx.basefee then return step ``Effect.basefee
  if a.isAppOf ``Tx.blobbasefee then return step ``Effect.blobbasefee
  if a.isConstOf ``caller then return step ``Effect.caller
  if a.isConstOf ``address then return step ``Effect.address
  if a.isAppOf ``readSlot then return step ``Effect.sload #[scalarArg a.appArg!] true
  if a.isAppOf ``sload then return step ``Effect.sload #[scalarArg a.appArg!]
  if a.isAppOf ``tload then return step ``Effect.tload #[scalarArg a.appArg!]
  if a.isAppOf ``logWords then
    let ds ← txWords a.appArg!
    let ts ← txWords a.appFn!.appArg!
    unless ds.size ≤ 7 do throwError "LOG data exceeds seven words"
    unless ts.size ≤ 4 do throwError "LOG takes at most four topics"
    return step ``Effect.log (#[mkRawNatLit ds.size] ++ ds ++ ts)
  if a.isAppOf ``logWord then
    let ts ← txWords a.appFn!.appArg!
    unless ts.size ≤ 4 do throwError "LOG takes at most four topics"
    return step ``Effect.log (#[mkRawNatLit 1, scalarArg a.appArg!] ++ ts)
  if a.getAppNumArgs ≥ 2 then
    let pair := #[scalarArg a.appFn!.appArg!, scalarArg a.appArg!]
    if a.isAppOf ``sstore then return step ``Effect.sstore pair
    if a.isAppOf ``tstore then return step ``Effect.tstore pair
  if let some (_,sum,x,y) := sum? a then
    return step (if sum then ``Tarn.Op.add else ``Tarn.Op.sub) #[scalarArg x,scalarArg y] true
  if (a.find? fun e => e.isConstOf ``tryCatch || e.isConstOf ``tryCatchThe || e.isConstOf ``MonadExceptOf.tryCatch).isSome then
    throwError "no rule for a handler, a revert must propagate"
  let place ← match a.getAppFn.constName? with
    | some c => declared c
    | none => pure m!""
  throwError "unsupported Tx primitive {a.getAppFn}{place}"

/-- The literal `n` of a test `x = n`. -/
def numberOf? (p : Expr) : Option Nat := do
  let x := p.appArg!
  let x := if x.isAppOf ``BitVec.toNat then x.appArg! else x
  if x.isAppOfArity ``OfNat.ofNat 3 then (x.getArg! 1).rawNatLit? else x.rawNatLit?

/-- The test that `e` ends with, where nothing else follows but a revert. -/
private partial def guarded? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Bind.bind 6 then guarded? e.appArg!
  else if e.isLambda then guarded? e.bindingBody!
  else if e.isAppOfArity ``_root_.ite 5 &&
    [``throw,``MonadExceptOf.throw].any e.appArg!.consumeMData.isAppOf then some (e.getArg! 1)
  else none

-- Read each alternative in its parent's lexical environment. The exporter
-- assigns global IDs, while siblings may reuse their local slot numbers.
-- `fault` is given the numbers that chose the arm where an error arose, the
-- outermost last: one of them is a selector.
partial def readArms (fault : IO.Ref (Array Nat)) (call : Expr) : ReadM Expr := do
  let start := (← get).depth
  modify fun s => {s with items := #[]}
  let v ← head #[] call
  unless v.isAppOf ``Except.ok do throwError "expected a terminal return"
  let t := v.appArg!
  let block (xs : Array Expr) : ReadM Expr := do
    let ap ← assembleAp (← get).items start (← apRet (xs.map valW))
    return ap.replace fun e => (varNo? e).map mkRawNatLit
  if t.isAppOfArity ``_root_.ite 5 then
    let c ← test (← condition (t.getArg! 1))
    let pre ← block #[mkApp (mkConst ``Cnd.word) c]
    let parent ← get
    let within (p : Expr) (x : ReadM Expr) : ReadM Expr := try x catch e =>
      if let some n := numberOf? p then fault.modify (·.push n)
      throw e
    let yes ← within (t.getArg! 1) (readArms fault (t.getArg! 3))
    set {parent with afns := (← get).afns}
    let no := readArms fault t.appArg!
    -- The last method of a table is read as a guard.
    let no ← match guarded? t.appArg! with
      | some p => within p no
      | none => no
    return mkApp3 (mkConst ``DAG.Arms.sel) pre yes no
  if t.isAppOfArity ``Tx.returnBytes 1 then
    let (shape,xs) ← bytesShape t.appArg!
    let xs ← items (← head #[] (natList xs.toList))
    return mkApp2 (mkConst ``DAG.Arms.bytes) (toExpr shape) (← block xs.toArray)
  if let some bs := thrown? t then
    let (shape,xs) ← bytesShape bs
    let xs ← items (← head #[] (natList xs.toList))
    return mkApp2 (mkConst ``DAG.Arms.reverts) (toExpr shape) (← block xs.toArray)
  if t.isAppOf ``Link.leave then
    if let some type ← tabled? (t.getArg! 0) then
      let table := partOf t.appArg! 1
      let out := (t.getArg! 1).isAppOf ``outside
      let (shape,more) ← if pairOfTables (t.getArg! 0).appArg! then do
          unless isTable (partOf table 0) && isTable (partOf table 1) do throwError "a turn must keep both fixed tables"
          pure (if out then [(false,0)] else [],#[])
        else if table.isAppOfArity ``Array.push 3 then do
          unless (table.getArg! 1).consumeMData.isAppOf ``DAG.filling && !out do
            throwError "a table grows in the loop that makes it, by one element at the end of each turn: `t := t.push x`"
          pure ([(false,1)],#[scalarArg (wordAsNat table.appArg!)])
        else if table.isAppOf ``DAG.filling then do
          unless out do throwError "each turn of a loop that makes a table adds one element to it: `t := t.push x`"
          pure ([(false,0)],#[])
        else if table.isAppOf ``DAG.table then pure (if out then [(false,0)] else [],#[])
        else throwError "a turn goes on with the table that it has, not with another one"
      let xs ← items (← head #[] (natList ((← stateWords type (partOf t.appArg! 0)) ++ more).toList))
      return mkApp2 (mkConst (if out then ``DAG.Arms.quit else ``DAG.Arms.next)) (toExpr shape) (← block xs.toArray)
    if let some (type,count) ← listed? (t.getArg! 0) then
      let a := t.appArg!
      let marks := if count == 1 then [(marked? (partOf a 1)).getD (mkConst ``DAG.growing)] else markers count (mkConst ``DAG.growing)
      if count == 1 then
        if let some (base,suffix) := append? (partOf a 1) then
          if isList base && suffix.isAppOfArity ``Tarn.bytesOf 2 then
            let parts ← fixedParts suffix
            let xs ← items (← head #[] (natList ((← stateWords type (partOf a 0)).toList ++ parts.map (scalarArg ·.2))))
            return mkApp2 (mkConst ``DAG.Arms.append) (toExpr (parts.map (·.1))) (← block xs.toArray)
      let lists ← (listsOf a count).zipWithM (fun list is => added is list) marks
      let ws := (lists.map (·.1)).flatten
      let xs ← items (← head #[] (natList ((← stateWords type (partOf a 0)).toList ++ ws.map scalarArg)))
      let arms := if (t.getArg! 1).isAppOf ``outside then ``DAG.Arms.quit else ``DAG.Arms.next
      return mkApp2 (mkConst arms) (toExpr (lists.map fun (ws,more) => (more.isNone,ws.length))) (← block xs.toArray)
  if t.isAppOf ``Link.leave then
    let xs ← items (← head #[] (← mkListLit (mkConst ``Nat) (← stateWords (t.getArg! 0) t.appArg!).toList))
    if (t.getArg! 1).isAppOf ``outside then return mkApp2 (mkConst ``DAG.Arms.quit) (toExpr [(false,0)]) (← block xs.toArray)
    return mkApp2 (mkConst ``DAG.Arms.next) (toExpr ([] : List (Bool × Nat))) (← block xs.toArray)
  if t.isAppOfArity ``landed 2 then
    let xs ← items (← head #[] (← mkListLit (mkConst ``Nat) (← stateWords (t.getArg! 0) t.appArg!).toList))
    return mkApp (mkConst ``DAG.Arms.pass) (← block xs.toArray)
  if t.isAppOfArity ``Link.joined 4 then
    let #[type,_,rest,arms] := t.getAppArgs | throwError "expected two paths that meet"
    -- After an arm that calls the return buffer holds another reply.
    if Joining.replies arms && usesReply rest then
      throwError "a reply from before an `if` is read after it, and one side makes a call. Read the word before the `if`, or raise `join_after` in Tarn.toml, so that what follows is compiled for each side."
    let .lam _ to body _ := arms.consumeMData | throwError "a join names what follows"
    let body ← withLocalDeclD `next to fun j => return (body.instantiate1 j).replace fun
      | .app f x => if f == j then some (mkApp2 (mkConst ``landed) type x) else none
      | _ => none
    let body := body.consumeMData
    unless body.isAppOfArity ``_root_.ite 5 do throwError "paths meet that no `if` parts"
    let c ← test (← condition (body.getArg! 1))
    let pre ← block #[mkApp (mkConst ``Cnd.word) c]
    let parent ← get
    let yes ← readArms fault (body.getArg! 3)
    set {parent with afns := (← get).afns}
    let no ← readArms fault body.appArg!
    let slot := parent.depth
    let count ← stateSize type
    set {parent with afns := (← get).afns, depth := slot + count}
    let vars ← (List.range count).mapM fun j => newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (slot+j))) false
    let rest ← readArms fault (onState rest #[← stateOf type vars])
    return mkAppN (mkConst ``DAG.Arms.join) #[pre,mkRawNatLit slot,mkRawNatLit count,yes,no,rest]
  if t.isAppOf ``Link.loop || t.isAppOf ``Link.filled then
    let breaks := t.isAppOf ``Link.filled
    let #[type,n,init,turn,rest] := t.getAppArgs | throwError "expected a loop"
    -- A turn that calls leaves another reply for the next one and the rest.
    if Joining.replies turn && (usesReply turn || usesReply rest) then
      throwError "a reply from before a loop is read in it or after it, and the loop makes a call"
    if let some words ← tabled? type then
      let table := partOf init 1
      let pair := pairOfTables type.appArg!
      let there := if pair then isTable (partOf table 0) && isTable (partOf table 1) else isTable table
      unless there do
        unless ← isEmptyTable table do throwError "a loop makes a table from an empty one, `#[]`, or changes one that an earlier loop made"
      let others := mkApp (unpaired turn) (unpaired rest)
      let nested := !there && (hasList_ others || hasTable others)
      let inits ← stateWords words (partOf init 0)
      let xs ← items (← head #[] (natList (inits.push (scalarArg n)).toList))
      let pre ← block xs.toArray
      let slot := (← get).depth
      modify fun s => {s with depth := slot + 1 + inits.size}
      let vars ← (List.range (1 + inits.size)).mapM fun j => newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (slot+j))) false
      let a ← stateOf words vars.tail
      let size := if there then table.appArg! else vars.head!
      let whole (table : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) words type.appArg! a table
      let kind := if there then table.getArg! 0 else mkRawNatLit (if nested then DAG.onKind slot else 3)
      let inside := if pair then whole table else whole (mkApp2 (mkConst (if there then ``DAG.table else ``DAG.filling)) kind size)
      let parent ← get
      let left ← if breaks then pure #[← mkAppOptM ``outside #[type]] else pure #[]
      let body ← withLocalDeclD `next (← mkArrow type (← mkArrow (mkConst ``Own) (mkConst ``Run))) fun next =>
        readArms fault (sized (onState turn (#[vars.head!,inside,next] ++ left)))
      set {parent with afns := (← get).afns}
      let after ← readArms fault (sized (onState rest #[whole (if there then table else mkApp2 (mkConst ``DAG.table) kind size)]))
      if nested then return mkAppN (mkConst ``DAG.Arms.upon) #[pre,mkRawNatLit slot,toExpr true,body,after]
      return mkAppN (mkConst (if there then ``DAG.Arms.loop else ``DAG.Arms.grow))
        (#[pre,mkRawNatLit slot] ++ (if there then #[] else #[mkRawNatLit 1]) ++ #[body,after])
    let words ← listed? type
    let onTable := words.isSome && hasTable (mkApp (unpaired turn) (unpaired rest))
    let count := (words.map (·.2)).getD 0
    let type := (words.map (·.1)).getD type
    -- A list that is open already, and the words that come behind it first.
    let open_ ← if words.isNone then pure none else do
      match (listsOf init count).findSome? marked? with
      | none => pure none
      | some m => do
        unless count == 1 do
          throwError "a loop adds to one list that is there before it. Of two lists that a loop around it writes that is the one which is handed over first"
        let (xs,some _) ← added m (partOf init 1) | unreachable!
        pure (some (m,xs))
    let packed ← if count == 1 && open_.isNone && !(partOf init 1).isAppOf ``List.nil then
        fixedParts (partOf init 1)
      else pure []
    if packed.isEmpty && words.isSome && open_.isNone && !(listsOf init count).all (·.isAppOf ``List.nil) then
      throwError "a list that a loop writes is empty before it, or one that an earlier loop or the turn around it writes"
    -- A list of its own while another one is needed later.
    let upon := words.isSome && open_.isNone && (onTable || hasList_ (unpaired turn) || hasList_ (unpaired rest))
    if upon then
      if count == 2 then throwError "a loop that writes two lists starts while another list lies open"
    let inits ← stateWords type (if words.isSome then partOf init 0 else init)
    let more := (open_.map (·.2)).getD (packed.map (·.2))
    let xs ← items (← head #[] (← mkListLit (mkConst ``Nat) (inits ++ (more.map scalarArg).toArray |>.push (scalarArg n)).toList))
    let pre ← block xs.toArray
    let slot := (← get).depth
    let whole (a list : Expr) := if words.isSome then
      let lists := match open_ with
        | some (m,_) => [again m list]
        | none => if upon then [held (DAG.onKind slot) list] else markers count list
      mkApp4 (mkConst ``Prod.mk [0,0]) type (listType count) a (bothLists lists) else a
    modify fun s => {s with depth := slot + 1 + inits.size}
    let vars ← (List.range (1 + inits.size)).mapM fun j =>
      newAtom (mkApp (mkConst ``E.var) (mkRawNatLit (slot+j))) false
    let a ← stateOf type vars.tail
    let parent ← get
    let left ← if breaks then pure #[← mkAppOptM ``outside #[← inferType (whole a (mkConst ``DAG.growing))]] else pure #[]
    let body ← withLocalDeclD `next (← mkArrow (← inferType (whole a (mkConst ``DAG.growing))) (← mkArrow (mkConst ``Own) (mkConst ``Run))) fun next =>
      readArms fault (onState turn (#[vars.head!,whole a (mkConst ``DAG.growing),next] ++ left))
    set {parent with afns := (← get).afns}
    if let some (m,_) := open_ then
      let later := if (m.find? (·.isConstOf ``DAG.growing)).isSome then ``DAG.growing else ``DAG.heaped
      let after ← readArms fault (onState rest #[whole a (mkConst later)])
      return mkAppN (mkConst ``DAG.Arms.more) #[pre,mkRawNatLit slot,mkRawNatLit (listKind m),mkRawNatLit more.length,body,after]
    if upon then
      let after ← readArms fault (onState rest #[whole a (mkConst ``DAG.heaped)])
      return mkAppN (mkConst ``DAG.Arms.upon) #[pre,mkRawNatLit slot,toExpr false,body,after]
    if !packed.isEmpty then
      if breaks || upon then throwError "a packed byte loop needs one buffer and no early exit"
      let after ← readArms fault (onState rest #[whole a (mkConst ``DAG.heaped)])
      return mkAppN (mkConst ``DAG.Arms.packed) #[pre,mkRawNatLit slot,toExpr (packed.map (·.1)),body,after]
    let arms := if words.isSome then ``DAG.Arms.grow else ``DAG.Arms.loop
    -- How many words the list has then, where that is known.
    let list ← if words.isNone then pure default else do
      if count == 2 || (← unsafe evalExpr DAG.Arms (mkConst ``DAG.Arms) body).carries then pure (mkConst ``DAG.heaped)
      else pure (mkApp (mkConst ``DAG.listed) (scalarArg (if breaks then vars.head! else n)))
    let after ← readArms fault (onState rest #[whole a list])
    let own := if words.isSome then #[pre,mkRawNatLit slot,mkRawNatLit count] else #[pre,mkRawNatLit slot]
    return mkAppN (mkConst arms) (own ++ #[body,after])
  if t.isAppOf ``Tx.relay || t.isAppOf ``Tx.bubble then
    return mkApp2 (mkConst ``DAG.Arms.relay) (toExpr (t.isAppOf ``Tx.relay)) (← block #[])
  if t.isAppOf ``Link.abort then
    let xs ← items (← head #[] t.appArg!)
    return mkApp (mkConst ``DAG.Arms.abort) (← block xs.toArray)
  if t.isAppOf ``Tx.destroy then
    let xs ← items (← head #[] (← mkListLit (mkConst ``Nat) [t.appArg!]))
    return mkApp (mkConst ``DAG.Arms.destroy) (← block xs.toArray)
  let last := if t.isAppOf ``deploy then ``DAG.Arms.deploy else ``DAG.Arms.leaf
  let xs ← items (← head #[] (if t.isAppOf ``deploy then t.appArg! else t))
  return mkApp (mkConst last) (← block xs.toArray)

deriving instance ToExpr for Tarn.Kernel.Part
deriving instance ToExpr for Tarn.Kernel.Out
deriving instance ToExpr for Tarn.Kernel.Node
deriving instance ToExpr for DAG.Read
deriving instance ToExpr for DAG.Head
deriving instance ToExpr for DAG.Ask
deriving instance ToExpr for DAG.Input
deriving instance ToExpr for DAG.Init
deriving instance ToExpr for DAG.Look
deriving instance ToExpr for DAG.Lead
deriving instance ToExpr for DAG.Out
deriving instance ToExpr for DAG.Front
deriving instance ToExpr for DAG.Pace
deriving instance ToExpr for DAG.Wide
deriving instance ToExpr for DAG.Grow
deriving instance ToExpr for DAG.Closed
deriving instance ToExpr for DAG.Flow
deriving instance ToExpr for DAG.Entry
deriving instance ToExpr for Trie

/-- Close a reader's local procedure table in dependency order. A
    nested action body uses the same table format as the outer entry. -/
def programArms (state : Reading) (tree : Expr) : MetaM Expr := do
  if state.afns.isEmpty then return tree
  let fs ← state.afns.mapM fun (target,params,results,body) => do
    if params.contains true || results.contains true then throwError "expected a word procedure"
    let body := body.replace fun e => (varNo? e).map mkRawNatLit
    mkAppM ``Prod.mk #[toExpr target.getPrefix.toString, ← mkAppM ``Prod.mk #[mkRawNatLit params.size,body]]
  let defs ← mkListLit (← inferType fs[0]!) fs.toList
  return (mkApp2 (mkConst ``DAG.Arms.program) defs tree)

end Tarn.Read
