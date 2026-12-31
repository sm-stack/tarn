import Tarn.Tx.Reader.Base

namespace Tarn.Read
open Lean Meta Elab Command Tx

/-! ### Bytes

What a source hashes, logs, sends or returns as bytes, as the words and pieces
of an open buffer. The same function reads it for the graph, where bytes of
the calldata are `DAG.copied`, and with its proof for the equation. -/

/-- A part of some bytes: the constructor of `Link.Bit` and its operands. -/
structure Part where
  kind : Name
  args : Array Expr

def Part.words (p : Part) : Bool := p.kind == ``Link.Bit.word
def Part.expr (p : Part) : Expr := mkAppN (mkConst p.kind) p.args
def partList (ps : List Part) : Expr :=
  let type := mkConst ``Link.Bit
  ps.foldr (fun p xs => mkApp3 (mkConst ``List.cons [0]) type p.expr xs) (mkApp (mkConst ``List.nil [0]) type)
def natList (xs : List Expr) : Expr :=
  let nat := mkConst ``Nat
  xs.foldr (fun x xs => mkApp3 (mkConst ``List.cons [0]) nat x xs) (mkApp (mkConst ``List.nil [0]) nat)

/-- Where the calldata is and what is known of lengths. None for the graph. -/
structure Proving where
  cd : Expr
  /-- Lengths below 2^64, and why. -/
  small : List (Expr × Expr)
  /-- Lists, how long each is, and why. -/
  lists : List (Expr × Expr × Expr)
  /-- Proofs naming suspended bytes through the current array stack. -/
  views : List (Expr × Expr)

/-- Bytes `whole`, their parts and why. After zeros that are not yet part of
    anything: how many bytes they fill up, and what follows them. -/
private structure Laid where
  whole : Expr
  parts : List Part
  proof : Expr
  zeros : Option (Expr × Laid) := none

def appended (a b : Expr) : Expr :=
  let type := toTypeExpr (List Nat)
  mkAppN (mkConst ``HAppend.hAppend [0,0,0]) #[type,type,type,mkApp2 (mkConst ``instHAppendOfAppend [0]) type
    (mkApp (mkConst ``List.instAppend [0]) (mkConst ``Nat)),a,b]

def append? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``Append.append 4 || e.isAppOfArity ``List.append 3 then
    some (e.appFn!.appArg!.consumeMData,e.appArg!.consumeMData) else none

/-- `from` and how many of the calldata, or for the graph what stands for it. -/
def copy? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``DAG.copied 2 then some (e.getArg! 0,e.appArg!)
  else if e.isAppOfArity ``DAG.whole 1 then some (mkNatLit 0,e.appArg!)
  else if e.isAppOfArity ``bytesAt 3 then some (e.getArg! 1,e.appArg!) else none

/-- How many bytes a reply has, and the reply. The graph has the word that the
    source took as its length, and so none where it took none. -/
private def reply? (graph : Bool) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``DAG.echoed 2 then some (e.getArg! 0,e.appArg!)
  else if !graph && e.isAppOfArity ``replyBytes 1 then
    let nat := mkConst ``Nat
    some (mkApp6 (mkConst ``HMod.hMod [0,0,0]) nat nat nat (mkApp2 (mkConst ``instHMod [0]) nat (mkConst ``Nat.instMod))
      (mkApp2 (mkConst ``List.length [0]) nat e.appArg!) (mkConst ``W),e.appArg!)
  else none

/-- What a revert has, if it is more than the data of an error. -/
def thrown? (e : Expr) : Option Expr :=
  if e.isAppOf ``throw || e.isAppOf ``MonadExceptOf.throw then
    let x := e.appArg!.consumeMData
    if [``HAppend.hAppend,``Append.append,``wordsBytes,``encoded,``replyBytes,``DAG.echoed,``Tarn.bytesOf,``bytesAt,``DAG.copied].any x.isAppOf then
      some x else none
  else none

private def nameOf (e : Expr) : MessageData := m!"{e.replace fun t => (copy? t).map fun _ => mkConst `«the bytes of an argument»}"

/-- How many bytes a part has where that is a number. -/
def Part.fixed (p : Part) : Option Nat :=
  if p.words then some 32 else if p.kind == ``Link.Bit.part then p.args[0]!.nat? <|> p.args[0]!.rawNatLit? else none
def Part.held (p : Part) : Bool := p.kind == ``Link.Bit.held
def Part.reply (p : Part) : Bool := p.kind == ``Link.Bit.reply

private def notBytes {α : Type} (e : Expr) : MetaM α := do
  let e := e.consumeMData
  if e.isAppOfArity ``replyBytes 1 then
    throwError "the bytes of a reply are written once their length is known: `let n ← replySize r.2` and `Core.req (decide (n < 2^64)) []` before them"
  if e.isAppOfArity ``DAG.packed 4 then throwError "what `Tx.forward` gives is the whole input of a call. `encoded` lays out any number of `bytes`"
  if e.isAppOfArity ``DAG.held 2 && e.appArg!.isAppOfArity ``DAG.listed 1 then
    throwError "a word list needs wordsBytes before it can be used as bytes"
  if e.isFVar then throwError "a list that a method holds is not bytes to write, unless a loop wrote it. `Tx.relay` returns a whole reply"
  throwError "bytes are made of words, bytes of the calldata or of a reply and the list that a loop wrote, not {nameOf e}"

/-- Why the open bytes are those of the words `ws`, as the last loop has it. -/
def bytesOf? (ws : Expr) : MetaM (Option Expr) := do
  (← getLCtx).findDeclRevM? fun d => do
    let some (_,bs,l) := (← instantiateMVars d.type).eq? | return none
    return if bs.getAppFn.isFVar && l.isAppOfArity ``wordsBytes 1 && l.appArg! == ws then some d.toExpr else none

/-- What the reader puts for a list that a loop writes. -/
def isList (e : Expr) : Bool := e.isConstOf ``DAG.growing || e.isConstOf ``DAG.heaped ||
  e.isAppOfArity ``DAG.listed 1 || e.isAppOfArity ``DAG.held 2

def held (kind : Nat) (list : Expr) : Expr :=
  mkApp2 (mkConst ``DAG.held) (mkRawNatLit kind) list

private def payload (list : Expr) : Expr :=
  if list.isAppOf ``DAG.held then list.appArg! else list

/-- List `m` as it is later, where the first of its loop is `list` then. -/
def again (m list : Expr) : Expr :=
  if m.isAppOf ``DAG.held then .app m.appFn! list else list

/-- What stands for each list of a loop with so many, all of them `list`. -/
def markers (count : Nat) (list : Expr) : List Expr :=
  if count == 2 then [held 3 list,held 6 list] else [held 3 list]

def hasList_ (e : Expr) : Bool := (e.find? isList).isSome

/-- What the reader puts for a table, with the word that has its size. -/
def isTable (e : Expr) : Bool := e.isAppOfArity ``DAG.table 2 || e.isAppOfArity ``DAG.filling 2
def hasTable (e : Expr) : Bool := (e.find? isTable).isSome

/-- The size and the words of a table as the graph has them. -/
def sized (e : Expr) : Expr := e.replace fun t =>
  if t.isAppOfArity ``Array.size 2 && isTable t.appArg! then some t.appArg!.appArg!
  else if t.isAppOfArity ``Link.cells 1 && isTable t.appArg! then
    some (mkApp2 (mkConst ``DAG.held) (t.appArg!.getArg! 0) (mkApp (mkConst ``DAG.listed) t.appArg!.appArg!))
  else none

def wordAsNat (x : Expr) : Expr := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) x

/-- The words of a list that is written out, and what is behind them: the list
    of a loop, or lists one after another. -/
private partial def wordsOf (e : Expr) : MetaM (List Expr × Option Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``List.nil then return ([],none)
  if e.isAppOfArity ``List.cons 3 then
    let (xs,rest) ← wordsOf e.appArg!
    return (e.appFn!.appArg!::xs,rest)
  if e.isFVar || isList e then return ([],some e)
  let e' ← whnfR e
  if e'.isAppOf ``List.nil || e'.isAppOf ``List.cons then return ← wordsOf e'
  if (append? e).isSome then return ([],some e)
  if e' == e then notBytes e
  wordsOf e'

private def uncounted : String := "how many words a list has is known after a loop in which each turn adds one and a turn that leaves adds none. " ++
  "Count them in a variable, and write `wordsBytes [32, count] ++ wordsBytes out` in place of `encoded [.ofWords out]`"

/-- How many words a list of a loop has, if the graph has a word for it. -/
private def lengthOf (list : Expr) : MetaM Expr := do
  let list := payload list
  unless list.isAppOfArity ``DAG.listed 1 do throwError uncounted
  return list.appArg!

/-- The word `x` where it is how long bytes or a list are. -/
def lengths (p : Option Proving) (e : Expr) : MetaM (Expr × Option Expr) := do
  unless (e.find? (·.isAppOf ``List.length)).isSome do return (e,none)
  match p with
  | none =>
    if (e.find? fun t => t.isAppOfArity ``List.length 2 && !(payload t.appArg!).isAppOfArity ``DAG.listed 1 && hasList_ t.appArg!).isSome then
      throwError uncounted
    return (e.replace fun t => do
      unless t.isAppOfArity ``List.length 2 do none
      let bs := payload t.appArg!.consumeMData
      if bs.isAppOfArity ``DAG.copied 2 || bs.isAppOfArity ``DAG.listed 1 || bs.isAppOfArity ``DAG.whole 1 then some bs.appArg!
      else if bs.isAppOfArity ``DAG.echoed 2 then some (bs.getArg! 0) else none,none)
  | some p =>
    let mut rules : SimpTheorems := {}
    rules ← rules.addConst ``Kernel.bytesAt_length
    rules ← rules.addConst ``Link.replied_length
    for (_,_,h) in p.lists do rules ← rules.add (.other `length) #[] h
    let (r,_) ← Simp.main e (← Simp.mkContext {failIfUnchanged := false} (simpTheorems := #[rules])) (methods := Simp.mkDefaultMethodsCore #[])
    return (r.expr,some (← r.getProof))

/-- Whether `e` is a word written as so many bytes. -/
private def isWord (e : Expr) (bytes : Nat) : MetaM Bool := do
  unless e.isAppOfArity ``Tarn.bytesOf 2 do return false
  return (← getNatValue? (e.getArg! 0)) == some bytes

/-- The number of the last bytes of a word that `e` is, fewer than all. -/
private def isPart (e : Expr) : MetaM (Option Nat) := do
  unless e.isAppOfArity ``Tarn.bytesOf 2 do return none
  let some n ← getNatValue? (e.getArg! 0) | return none
  return if 0 < n && n < 32 then some n else none

/-- Width and payload of every fixed-size piece before or inside a byte loop. -/
partial def fixedParts (e : Expr) : MetaM (List (Nat × Expr)) := do
  let e := e.consumeMData
  if let some (a,b) := append? e then return (← fixedParts a) ++ (← fixedParts b)
  if e.isAppOfArity ``Tarn.bytesOf 2 then
    if let some n ← getNatValue? (e.getArg! 0) then
      if 0 < n && n ≤ 32 then return [(n,e.appArg!)]
  throwError "a packed loop appends bytesOf of one to 32 bytes"

/-- The first part of some bytes is a selector: that, the rest and why. -/
private partial def typed? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``callData 2 then
    return some (e.getArg! 0,mkApp (mkConst ``wordsBytes) e.appArg!,← mkEqRefl e)
  if ← isWord e 4 then
    return some (e.appArg!,natList [],← mkEqSymm (← mkAppM ``List.append_nil #[e]))
  let some (a,b) := append? e | return none
  let some (s,rest,h) ← typed? a | return none
  let is ← mkAppM ``List.append_assoc #[mkApp2 (mkConst ``Tarn.bytesOf) (mkNatLit 4) s,rest,b]
  return some (s,appended rest b,← mkEqTrans (← mkAppM ``congrArg #[← withLocalDeclD `x (toTypeExpr (List Nat)) fun x => mkLambdaFVars #[x] (appended x b),h]) is)

mutual
/-- `e` before `after`. -/
private partial def laid (p : Option Proving) (e : Expr) (after : Laid) : MetaM Laid := do
  let e := e.consumeMData
  let whole := appended e after.whole
  let done (parts : List Part) (rule : MetaM Expr) : MetaM Laid := do
    let some p := p | return {whole,parts,proof := default}
    return {whole,parts,proof := ← mkExpectedTypeHint (← rule) (← mkEq whole (mkApp2 (mkConst ``Link.flat) p.cd (partList parts)))}
  if let some (off,len) := copy? e then
    match after.zeros with
    | none => return ← done (⟨``Link.Bit.raw,#[off,len]⟩::after.parts) (mkAppM ``Link.put_raw #[off,len,after.proof])
    | some (n,rest) =>
      unless n == len || (← isDefEq n len) do throwError "zeros fill up other bytes than those before them"
      return ← done (⟨``Link.Bit.bytes,#[off,len]⟩::rest.parts) (mkAppM ``Link.put_bytes #[off,len,rest.proof])
  if let some (n,d) := reply? p.isNone e then
    let part (full : Bool) (more : List Part) := (⟨``Link.Bit.reply,#[toExpr full,n,d]⟩ : Part) :: more
    match after.zeros with
    | none => return ← done (part false after.parts) (mkAppM ``Link.put_reply #[d,after.proof])
    | some (m,rest) =>
      unless n == m || (← isDefEq n m) do throwError "zeros fill up other bytes than those before them"
      return ← done (part true rest.parts) (mkAppM ``Link.put_filled #[d,rest.proof])
  if let some (a,b) := append? e then
    let b ← laid p b after
    let a ← laid p a b
    let some _ := p | return {a with whole}
    return {a with whole, proof := ← mkAppM ``Link.put_joined #[a.proof]}
  if after.zeros.isSome then throwError "`Tx.padding` follows bytes of an argument or of a reply, and nothing else"
  if e.isAppOfArity ``Tx.padding 1 then
    return {whole,parts := after.parts,proof := default,zeros := some (e.appArg!,after)}
  if e.isAppOf ``List.nil then return ← done after.parts (mkAppM ``Link.put_none #[after.proof])
  if ← isWord e 32 then
    return ← done (⟨``Link.Bit.word,#[e.appArg!]⟩::after.parts) (mkAppM ``Link.put_word #[e.appArg!,after.proof])
  if let some n ← isPart e then
    return ← done (⟨``Link.Bit.part,#[mkNatLit n,e.appArg!]⟩::after.parts) (mkAppM ``Link.put_part #[mkNatLit n,e.appArg!,after.proof])
  if e.isAppOfArity ``wordsBytes 1 then
    let (ws,list) ← wordsOf e.appArg!
    let words := ws.map fun w => (⟨``Link.Bit.word,#[w]⟩ : Part)
    let some list := list | return ← done (words ++ after.parts) (mkAppM ``Link.put_words #[natList ws,after.proof])
    let (behind,is) ← match append? list with
      | some (a,b) => do
        let bytes (x : Expr) := mkApp (mkConst ``wordsBytes) x
        let r ← laid p (appended (bytes a) (bytes b)) after
        pure (r.parts,← if p.isSome then mkAppM ``Link.put_split #[a,b,r.proof] else pure default)
      | none => pure (⟨``Link.Bit.held,#[list]⟩::after.parts,← if p.isSome then mkAppM ``Link.put_held #[list,after.proof] else pure default)
    let mut is := is
    if p.isSome then
      let mut behind := list
      for w in ws.reverse do
        is ← mkAppM ``Link.put_before #[w,behind,is]
        behind := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) w behind
    let proof := is
    return ← done (words ++ behind) (pure proof)
  if e.isAppOfArity ``encoded 1 then
    let (parts,h) ← encodedParts p e.appArg!
    return ← done (parts ++ after.parts) (mkAppM ``Link.put_some #[h,after.proof])
  if (← getMVars e).isEmpty && !e.isFVar && !e.isAppOfArity ``replyBytes 1 then
    if let some e' ← unfoldDefinition? e then return ← laid p e' after
  notBytes e

/-- The parts of `encoded as`, and why. -/
private partial def encodedParts (p : Option Proving) (as : Expr) : MetaM (List Part × Expr) := do
  let rec args (e : Expr) : MetaM (List Expr) := do
    let e := e.consumeMData
    if e.isAppOf ``List.nil then return []
    if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg!.consumeMData :: (← args e.appArg!)
    let e' ← whnfR e
    if e' == e then throwError "`encoded` takes a list of arguments that is written out, not {e}"
    args e'
  let as ← args as
  let nil : Laid := ⟨natList [],[],← match p with
    | some p => mkEqRefl (mkApp2 (mkConst ``Link.flat) p.cd (partList []))
    | none => pure default,none⟩
  -- Each argument as a word or the parts of its tail, and why.
  let rec item (a : Expr) : MetaM (Sum Expr (List Part) × Expr) := do
    if a.isAppOfArity ``Arg.word 1 then
      let is ← if p.isSome then mkEqRefl a else pure default
      return (.inl a.appArg!,is)
    if a.isAppOfArity ``Arg.ofBytes 1 then
      if let some (off,len) := copy? a.appArg!.consumeMData then
        let is ← match p with
          | some p => pure (mkApp3 (mkConst ``Link.of_bytes) p.cd off len)
          | none => pure default
        return (.inr [⟨``Link.Bit.word,#[len]⟩,⟨``Link.Bit.bytes,#[off,len]⟩],is)
      if let some (n,d) := reply? p.isNone a.appArg!.consumeMData then
        let is ← match p with
          | some p => pure (mkApp2 (mkConst ``Link.of_reply) p.cd d)
          | none => pure default
        return (.inr [⟨``Link.Bit.word,#[n]⟩,⟨``Link.Bit.reply,#[toExpr true,n,d]⟩],is)
      let bs ← laid p a.appArg! nil
      if bs.zeros.isSome then throwError "`Arg.ofBytes` adds the zeros after its bytes"
      if let [⟨``Link.Bit.held,#[list]⟩] := bs.parts then
        let (n,is) ← match p with
          | none => pure (← lengthOf list,default)
          | some p =>
            let some (_,n,h) := p.lists.find? (·.1 == list) | throwError "a list of unknown length"
            pure (n,← mkAppM ``Link.of_words #[p.cd,list,h])
        return (.inr [⟨``Link.Bit.word,#[mkApp2 (mkConst ``wmul) (mkRawNatLit 32) n]⟩,⟨``Link.Bit.held,#[list]⟩],is)
      let some n := bs.parts.foldlM (fun n q => q.fixed.map (n + ·)) 0
        | throwError "`Arg.ofBytes` takes the bytes of an argument or of a reply, the words of a list or so many bytes of words, not {nameOf a.appArg!}"
      let zeros : List Part := if n % 32 == 0 then [] else [⟨``Link.Bit.part,#[mkNatLit (32 - n % 32),mkRawNatLit 0]⟩]
      let is ← match p with
        | none => pure default
        | some p => do
          let n := mkNatLit n
          let (parts,more) := (partList bs.parts,partList zeros)
          let count ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq (mkApp2 (mkConst ``Link.total) (mkNatLit 0) parts) n)
          let flat := mkApp2 (mkConst ``Link.flat) p.cd more
          let zeros ← mkExpectedTypeHint (← mkEqRefl flat) (← mkEq (mkApp (mkConst ``Tx.padding) n) flat)
          let is ← mkAppM ``Link.put_last #[bs.proof]
          pure (mkAppN (mkConst ``Link.of_known) #[p.cd,a.appArg!,parts,more,n,is,count,zeros])
      return (.inr (⟨``Link.Bit.word,#[mkNatLit n]⟩ :: bs.parts ++ zeros),is)
    if a.isAppOfArity ``Arg.ofWords 1 then
      if let ([],some list) ← wordsOf a.appArg! then
        let (n,is) ← match p with
          | none => pure (← lengthOf list,default)
          | some p =>
            let some (_,n,h) := p.lists.find? (·.1 == list) | throwError "a list of unknown length"
            pure (n,← mkAppM ``Link.of_held #[p.cd,list,h])
        return (.inr [⟨``Link.Bit.word,#[n]⟩,⟨``Link.Bit.held,#[list]⟩],is)
    if a.isAppOfArity ``Arg.tail 1 then
      let bs ← laid p a.appArg! nil
      if bs.zeros.isSome then throwError "`Tx.padding` follows bytes of an argument, and nothing else"
      let is ← match p with
        | some p => mkAppM ``Link.of_tail #[p.cd,← mkAppM ``Link.put_last #[bs.proof]]
        | none => pure default
      return (.inr bs.parts,is)
    let some a' ← unfoldDefinition? a | throwError "an argument of `encoded` is `Arg.word`, `Arg.tail` or one of the `Arg.of` functions, not {a}"
    item a'.consumeMData
  let items ← as.mapM item
  let itemExpr : Sum Expr (List Part) → Expr
    | .inl x => mkApp (mkConst ``Link.Item.word) x
    | .inr ps => mkApp (mkConst ``Link.Item.tail) (partList ps)
  let listOf (type : Expr) (xs : List Expr) := xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [0]) type x l) (mkApp (mkConst ``List.nil [0]) type)
  let all := items.map (·.1)
  -- From the left: how far the tails so far reach, as a number while none
  -- has a length of its own, then that number and the parts since.
  let rec heads (rest : List (Sum Expr (List Part))) (at_ : Expr) (n : Nat) (since : List Part) : MetaM (List Expr × Expr) := do
    match rest with
    | [] =>
      let nothing := natList []
      let is ← if p.isNone then pure default else
        mkExpectedTypeHint (← mkEqRefl (mkApp (mkConst ``wordsBytes) nothing)) (mkApp3 (mkConst ``Link.Head) (listOf (mkConst ``Link.Item) []) at_ nothing)
      return ([],is)
    | .inl x :: rest =>
      let (hs,h) ← heads rest at_ n since
      return (x::hs,← if p.isSome then mkAppM ``Link.head_word #[x,h] else pure default)
    | .inr ps :: rest =>
      let (now,is) ← if since.isEmpty then pure (mkNatLit n,default) else do
        if since.any (·.reply) then throwError "the bytes of a reply are the last tail of `encoded`"
        let sum (a b : Expr) := mkApp2 (mkConst ``wadd) a b
        let mut lens : Option Expr := none
        let mut most := n
        let mut spans := #[]
        for q in since do
          if let some k := q.fixed then
            most := most + k
            spans := spans.push (mkApp (mkConst ``Link.Span.fixed) (mkRawNatLit k),← mkEqRefl (mkNatLit k))
            continue
          let (size,is) ← match q.kind with
            | ``Link.Bit.raw => pure (q.args[1]!,← mkEqRefl q.args[1]!)
            | ``Link.Bit.held => match p with
              | none => pure (mkApp2 (mkConst ``wmul) (mkRawNatLit 32) (← lengthOf q.args[0]!),default)
              | some p =>
                let some (_,n,h) := p.lists.find? (·.1 == q.args[0]!) | throwError "a list of unknown length"
                pure (mkApp2 (mkConst ``wmul) (mkRawNatLit 32) n,← mkAppM ``Link.span_held #[h])
            | _ =>
              let size := mkApp2 (mkConst ``wand) (sum q.args[1]! (mkRawNatLit 31)) (mkRawNatLit (W-32))
              let some p := p | pure (size,default)
              let some (_,h) := p.small.find? (·.1 == q.args[1]!) | throwError "the length {q.args[1]!} has no bound. Take the bytes with `bytes`"
              pure (size,← mkAppM ``Link.span_bytes #[q.args[0]!,h])
          lens := some ((lens.map (sum · size)).getD size)
          spans := spans.push (mkApp (mkConst ``Link.Span.word) size,is)
        let place := sum (mkRawNatLit most) lens.get!
        let is ← if p.isNone then pure default else do
          let mod (x : Expr) := mkAppM ``HMod.hMod #[x,mkConst ``W]
          let mut all := mkConst ``True.intro
          for (q,span,is) in (since.toArray.zip spans).reverse do
            let is ← if q.held || q.kind == ``Link.Bit.bytes then pure is else mkAppM ``Link.same_size #[is]
            let same ← mkEq (← mod (mkApp (mkConst ``Link.Bit.size) q.expr)) (← mod (mkApp (mkConst ``Link.Span.size) span))
            all := mkApp4 (mkConst ``And.intro) same (← inferType all) (← mkExpectedTypeHint is same) all
          let bs := partList since
          let list := listOf (mkConst ``Link.Span) (spans.map (·.1)).toList
          let whole ← mkExpectedTypeHint all (mkApp2 (mkConst ``Link.Spans) bs list)
          pure (mkAppN (mkConst ``Link.placed) #[mkRawNatLit n,bs,list,whole])
        pure (place,is)
      let is ← if p.isNone then pure default else do
        let mod (x : Expr) := mkAppM ``HMod.hMod #[x,mkConst ``W]
        let is ← if since.isEmpty then mkAppM ``Link.same_size #[← mkExpectedTypeHint (← mkEqRefl now) (← mkEq at_ now)] else pure is
        mkExpectedTypeHint is (← mkEq (← mod at_) (← mod now))
      let known (ps : List Part) := (ps.takeWhile (·.fixed.isSome)).foldl (fun n q => n + q.fixed.getD 0) n
      let (hs,h) ← heads rest (mkApp2 (mkConst ``Link.total) at_ (partList ps)) (if since.isEmpty then known ps else n)
        (if since.isEmpty then ps.dropWhile (·.fixed.isSome) else since ++ ps)
      return (now::hs,← if p.isSome then mkAppM ``Link.head_tail #[partList ps,is,h] else pure default)
  let n := 32 * items.length
  let (hs,h) ← heads all (mkRawNatLit n) n []
  let parts := hs.map (fun x => (⟨``Link.Bit.word,#[x]⟩ : Part)) ++ all.flatMap fun | .inl _ => [] | .inr ps => ps
  let some p := p | return (parts,default)
  -- `as` is the list of these arguments.
  let type := mkConst ``Arg
  let mut same ← mkEqRefl (listOf type [])
  for (_,is) in items.reverse do
    let cons := mkApp (mkConst ``List.cons [0]) type
    same ← mkCongr (← mkCongrArg cons is) same
  let list := listOf (mkConst ``Link.Item) (all.map itemExpr)
  let len := mkApp2 (mkConst ``List.length [0]) (mkConst ``Link.Item) list
  let start ← mkAppM ``HMul.hMul #[mkNatLit 32,len]
  let h ← mkExpectedTypeHint h (mkApp3 (mkConst ``Link.Head) list start (natList hs))
  let is ← mkAppM ``Link.encoded_bits #[p.cd,list,h]
  let whole := mkApp (mkConst ``encoded) (listOf type as)
  let eq ← mkCongrArg (mkConst ``encoded) same
  let some (_,_,mid) := (← inferType eq).eq? | throwError "expected an equation"
  let is ← mkExpectedTypeHint is (← mkEq mid (mkApp2 (mkConst ``Link.flat) p.cd (partList parts)))
  return (parts,← mkExpectedTypeHint (← mkEqTrans eq is) (← mkEq whole (mkApp2 (mkConst ``Link.flat) p.cd (partList parts))))
end

/-- Bytes as a selector or none, the words before the first piece and the
    pieces. With their proof also what they are equal to, and why. -/
def layBytes (p : Option Proving) (e : Expr) : MetaM (Option Expr × List Expr × List Part × Option (Expr × Expr)) := do
  let (e,shorter) ← lengths p e
  let front ← typed? e
  let body := match front with
    | some (_,b,_) => b
    | none => e
  let nil : Laid := ⟨natList [],[],← match p with
    | some p => mkEqRefl (mkApp2 (mkConst ``Link.flat) p.cd (partList []))
    | none => pure default,none⟩
  let out ← laid p body nil
  if out.zeros.isSome then throwError "`Tx.padding` follows bytes of an argument or of a reply, and nothing else"
  let xs := (out.parts.takeWhile (·.words)).map (·.args[0]!)
  let ps := out.parts.dropWhile (·.words)
  if ps.tail.any (·.held) && !ps.all (·.held) then throwError "adjacent lists follow the leading words without intervening pieces"
  let sel := front.map (·.1)
  let some p := p | return (sel,xs,ps,none)
  let is ← mkAppM ``Link.put_last #[out.proof]
  let words := natList xs
  let bits := partList ps
  let split := mkApp2 (mkConst ``Link.flat) p.cd (appended' (← mkAppM ``List.map #[mkConst ``Link.Bit.word,words]) bits)
  let is ← mkExpectedTypeHint is (← mkEq body split)
  let named (list : Expr) : MetaM Expr := do
    if let some h := p.views.lookup list then return h
    let some h ← bytesOf? list | throwError "a list that is not the one of the loop"
    return h
  let rec span : List Part → MetaM Expr
    | [q] => do mkAppM ``Link.last_held #[p.cd,q.args[0]!,← named q.args[0]!]
    | q::qs => do mkAppM ``Link.more_held #[p.cd,q.args[0]!,partList qs,← named q.args[0]!,← span qs]
    | [] => throwError "expected an open list"
  let is ← match ps with
    | ⟨``Link.Bit.held,#[list]⟩::more => do
      if more.any (·.held) then
        match sel with
        | none => mkAppM ``Link.lead_span #[p.cd,words,bits,← span ps,is]
        | some s => mkAppM ``Link.lead_typed_span #[p.cd,s,words,bits,← span ps,is]
      else
        let more := partList more
        let held ← named list
        match sel with
        | none => mkAppM ``Link.lead_held #[p.cd,words,list,more,held,is]
        | some s => mkAppM ``Link.lead_typed_held #[p.cd,s,words,list,more,held,is]
    | _ => match sel with
      | none => mkAppM ``Link.lead #[p.cd,words,bits,is]
      | some s => mkAppM ``Link.lead_typed #[p.cd,s,words,bits,is]
  let is ← match front with
    | some (_,_,h) => mkEqTrans h is
    | none => pure is
  let is ← match shorter with
    | some h => mkEqTrans h is
    | none => pure is
  let some (_,_,to) := (← inferType is).eq? | throwError "expected an equation"
  return (sel,xs,ps,some (to,is))
where
  appended' (a b : Expr) : Expr :=
    let type := mkApp (mkConst ``List [0]) (mkConst ``Link.Bit)
    mkAppN (mkConst ``HAppend.hAppend [0,0,0]) #[type,type,type,mkApp2 (mkConst ``instHAppendOfAppend [0]) type
      (mkApp (mkConst ``List.instAppend [0]) (mkConst ``Link.Bit)),a,b]

/-- What the shape of bytes says for a list. -/
def listKind (list : Expr) : Nat :=
  if list.isAppOf ``DAG.held then (list.getArg! 0).rawNatLit?.get!
  else 3

/-- Bytes as the exporter takes them: their shape and its operands. -/
def bytesShape (e : Expr) : MetaM (List Nat × Array Expr) := do
  let (sel,xs,ps,_) ← layBytes none e
  let kind (p : Part) := match p.kind,p.fixed with
    | ``Link.Bit.part,some n => 32 + n
    | ``Link.Bit.reply,_ => if p.args[0]!.isConstOf ``Bool.true then 4 else 5
    | ``Link.Bit.held,_ => listKind p.args[0]!
    | k,_ => [``Link.Bit.word,``Link.Bit.bytes,``Link.Bit.raw].idxOf k
  let args (p : Part) := if p.held then #[] else if p.reply || p.kind == ``Link.Bit.part then
    #[scalarArg p.args[1]!] else p.args.map scalarArg
  return ([if sel.isSome then 1 else 0,xs.length,ps.length] ++ ps.map kind,
    sel.toArray.map scalarArg ++ (xs.map scalarArg).toArray ++ (ps.map args).foldl (· ++ ·) #[])

/-- The marker of bytes that are taken by `who`, with operands of its own. -/
def bytesHead (who : Nat) (own : Array Expr) (e k : Expr) : MetaM (Option ActionHead) := do
  let (shape,xs) ← bytesShape e
  return marked DAG.bytesCount (#[mkRawNatLit who,mkRawNatLit own.size] ++ (shape.map mkRawNatLit).toArray ++ own.map scalarArg ++ xs) k

/-- Bytes whose number the source fixes: the selector, the words, the pieces
    behind them, and of each part its word, its first byte and how many. None
    where a piece has over 32 bytes, which no part of one word is. -/
def fixedBytes? (e : Expr) : MetaM (Option (Option Expr × List Expr × List Part × List (Expr × Nat × Nat))) := do
  let (sel,xs,ps,_) ← layBytes none e
  if sel.isNone && xs.isEmpty && ps.isEmpty then return none
  let some cuts := ps.mapM fun p => (p.fixed.filter (· ≤ 32)).map fun n => (p.args.back!,32-n,n) | return none
  if sel.toList.length + xs.length + cuts.length > 7 then return none
  return some (sel,xs,ps,(sel.map (·,28,4)).toList ++ xs.map (·,0,32) ++ cuts)

def fullReply (a : Expr) : Bool :=
  a.isAppOfArity ``Tx.precompileReply 2 || a.isAppOfArity ``Tx.precompileSliceReply 3

def usesReply (e : Expr) : Bool := (e.find? (·.isConstOf ``DAG.latest)).isSome

-- After another call the return buffer holds another reply.
def forget (k : Expr) : MetaM Unit := do
  if usesReply k then throwError "a reply is read after another call replaced it"

def isReply (e : Expr) : MetaM Unit := do
  unless e.consumeMData.isConstOf ``DAG.latest do throwError "expected the reply of the last call, not {e}"

/-- Whether a call's input has a form of its own, with no buffer. -/
def plainInput (e : Expr) : Bool :=
  let e := e.consumeMData
  [``List.nil,``DAG.whole,``wordsBytes,``callData,``DAG.packed].any e.isAppOf && !hasList_ e

-- The form of a call's input, and its words.
private def askInput (e : Expr) : MetaM (Nat × Array Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``List.nil then return (0,#[])
  if e.isAppOfArity ``DAG.whole 1 then return (2,#[e.appArg!])
  if e.isAppOfArity ``wordsBytes 1 then return (0,← txWords e.appArg!)
  if e.isAppOfArity ``callData 2 then
    return (1,#[scalarArg (e.getArg! 0)] ++ (← txWords e.appArg!))
  if e.isAppOfArity ``DAG.packed 4 then
    let #[sel,words,off,len] := e.getAppArgs | unreachable!
    let xs ← txWords words
    let sum (a b : Expr) := mkApp2 (mkConst ``wadd) a b
    let len := scalarArg len
    let whole := mkApp2 (mkConst ``wand) (sum len (mkRawNatLit 31)) (mkRawNatLit (W-32))
    return (4,#[scalarArg sel,scalarArg off,len,sum (mkRawNatLit (32*(xs.size+1))) len,sum (mkRawNatLit (4+32*xs.size)) whole] ++ xs)
  throwError "the input of a call is wordsBytes, callData, what Tx.forward gives or all of calldata, not {e}"

def askHead (q input k : Expr) : MetaM (Option ActionHead) := do
  let kinds := #[``DAG.Ask.call,``DAG.Ask.callcode,``DAG.Ask.delegate,``DAG.Ask.static]
  let some kind := kinds.findIdx? q.isAppOf | throwError "unsupported call {q}"
  forget k
  let k := .lam `status (mkConst ``Nat) (k.beta #[.bvar 0,mkConst ``DAG.latest]) .default
  unless plainInput input do return ← bytesHead (kind+2) q.getAppArgs input k
  let (form,xs) ← askInput input
  return marked DAG.askCount (#[mkRawNatLit kind,mkRawNatLit form] ++ q.getAppArgs.map scalarArg ++ xs) k

-- A creation and its form. The image is no operand, as for `deploy`: its
-- definition goes into the equation and its length into the layout.
def madeHead (value salt init k : Expr) : MetaM (Option ActionHead) := do
  let salted ← match salt.consumeMData with
    | .app (.const ``Option.none _) _ => pure none
    | .app (.app (.const ``Option.some _) _) x => pure (some (scalarArg x))
    | e => throwError "the salt of a creation is none or some word, not {e}"
  let (form,xs) ← if init.consumeMData.isAppOfArity ``embed 2 then
      pure (3,← txWords init.consumeMData.appArg!) else askInput init
  if form == 4 then throwError "what Tx.forward gives is the input of a call and no initcode"
  forget k
  let k := .lam `address (mkConst ``Nat) (k.beta #[.bvar 0,mkConst ``DAG.latest]) .default
  return marked DAG.createCount (#[mkRawNatLit (if salted.isSome then 1 else 0),mkRawNatLit form,scalarArg value] ++
    salted.toArray ++ xs) k

-- Materialize the four possible output words once, addressed by literal lane.
partial def probeHead (p ws len k : Expr) : MetaM ActionHead := do
  let some addr ← getNatValue? (← whnf (mkApp (mkConst ``Precompile.addr) p))
    | throwError "expected a literal precompile"
  let rec words (xs : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let xs ← whnf xs
    if xs.isAppOf ``List.nil then return acc
    unless xs.isAppOf ``List.cons do throwError "expected a fixed precompile input"
    words xs.appArg! (acc.push (scalarArg xs.appFn!.appArg!))
  let args ← words ws #[]
  let n ← if let some n ← getNatValue? (← withTransparency .all (whnf len)) then pure n
    else if ← isDefEq len (mkNatLit (32*args.size)) then pure (32*args.size)
    else throwError "a precompile prefix needs a fixed byte count, got {len}"
  let nat := mkConst ``Nat
  let rec binds (ok : Expr) (i : Nat) (xs : Array Expr) : MetaM Expr := do
    if i < 4 then
      let next ← withLocalDeclD `word nat fun x => do mkLambdaFVars #[x] (← binds ok (i+1) (xs.push x))
      return ← mkAppOptM ``Bind.bind #[mkConst ``Tx,none,nat,toTypeExpr (List Nat),
        mkApp (mkConst ``DAG.codeWord) (mkRawNatLit i),next]
    let r := mkApp2 (mkConst ``Link.AnswerWords.mk) ok (.lam `i nat (mkRawNatLit 0) .default)
    return ← Meta.transform (k.beta #[r]) (pre := fun e => do
      if e.isAppOfArity ``Link.AnswerWords.status 1 && e.appArg! == r then return .done ok
      unless e.isAppOfArity ``Link.AnswerWords.word 2 && e.appFn!.appArg! == r do return .continue
      let some i ← getNatValue? (← withTransparency .all (whnf e.appArg!)) | throwError "expected a literal precompile lane"
      let some x := xs[i]? | throwError "precompile output exceeds four words"
      return .done x)
  let cont ← withLocalDeclD `status nat fun ok => do mkLambdaFVars #[ok] (← binds ok 0 #[])
  let some h := marked DAG.probeCount (#[mkRawNatLit addr,mkRawNatLit n] ++ args) cont | unreachable!
  return h

-- One bind for the copy and one for each word. What follows may use a word
-- only by a literal index.
def copyHead (a off n k : Expr) : MetaM ActionHead := do
  let some n ← getNatValue? n | throwError "a copy of code takes a literal number of words"
  unless 1 ≤ n && n ≤ 7 do throwError "a copy of code takes one to seven words"
  let nat := mkConst ``Nat
  let tagged (x : Expr) := mkApp (mkConst ``taggedWord) x
  let rec binds (i : Nat) (xs : Array Expr) : MetaM Expr := do
    if i < n then
      let next ← withLocalDeclD `word nat fun x => do mkLambdaFVars #[x] (← binds (i+1) (xs.push x))
      return ← mkAppOptM ``Bind.bind #[mkConst ``Tx,none,nat,toTypeExpr (List Nat),
        mkApp (mkConst ``DAG.codeWord) (mkRawNatLit i),next]
    let words := mkApp (mkConst ``DAG.given) (← mkListLit (mkConst ``U256) (xs.map tagged).toList)
    let body ← Meta.transform (k.beta #[words]) (pre := fun e => do
      unless e.isAppOfArity ``DAG.given 2 do return .continue
      let some j ← getNatValue? (← instantiateMVars e.appArg!) | return .continue
      let some x := xs[j]? | throwError "word {j} of a copy of {n} words"
      return .done (tagged x))
    if (body.find? (·.isConstOf ``DAG.given)).isSome then
      throwError "the words of a copy of code are read by a literal index"
    return body
  let some h := marked DAG.copyCount #[mkRawNatLit n,scalarArg a,scalarArg off] (.lam `copied nat (← binds 0 #[]) .default)
    | unreachable!
  return h

/-- A checked sum or difference of two U256, whether it is a sum and its
    operands: as `specializeTx` leaves it, or lifted from ordinary functions in
    an entry that is read as it is written. -/
def sum? (a : Expr) : Option (Bool × Bool × Expr × Expr) := do
  let pick (x : Expr) (lifted : Bool) (add sub : Name) := do
    let sum := x.isAppOf add
    unless sum || x.isAppOf sub do none
    unless x.getAppNumArgs ≥ 2 do none
    some (lifted,sum,x.appFn!.appArg!,x.appArg!)
  if [``liftM,``monadLift,``MonadLiftT.monadLift].any a.isAppOf then
    let x := a.appArg!.consumeMData
    unless x.isAppOfArity ``HAdd.hAdd 6 || x.isAppOfArity ``HSub.hSub 6 do none
    unless (x.getArg! 0).isConstOf ``U256 do none
    pick x true ``HAdd.hAdd ``HSub.hSub
  else pick a false ``Surface.Checked.add ``Surface.Checked.sub

end Tarn.Read
