/- Ordered entries share the scalar reader with the Pure frontend. -/
import Tarn.Tx.ProbeLift
import Tarn.Surface.Read
import Tarn.Tx.SignedLink
import Tarn.Tx.Immutable
import Tarn.Tx.Turns
import Tarn.Tx.Affine
import Tarn.Tx.Written
import Tarn.Tx.WordLoops
import Tarn.Tx.Place
import Tarn.Tx.Joining
import Tarn.Tx.Export
import Tarn.Tx.Parts

namespace Tarn.Read
open Lean Meta Elab Command Tx

register_option tarn.joins : Nat := {
  defValue := 256
  descr := "a method in which paths meet is compiled with one copy of what follows if two would repeat more steps than this"
}

/-- The key `join_after` of the project's `Tarn.toml`. Only `tarn` reads the
    manifest: before it starts Lake it leaves the number in `.lake/join_after`
    beside this file, or nothing where there is no key. The option goes before
    it. -/
private def joinAfter : CommandElabM Nat := do
  let o ← getOptions
  if o.contains `tarn.joins then return tarn.joins.get o
  let path ← try IO.FS.realPath (← getFileName) catch _ => return tarn.joins.get o
  let file := path.parent.getD "." / ".lake" / "join_after"
  unless ← file.pathExists do return tarn.joins.get o
  let key := (← IO.FS.readFile file).trimAscii.toString
  if key.isEmpty then return tarn.joins.get o
  let some n := key.toNat? | throwError "{file} holds no number. Any command of tarn writes it again after you remove it"
  return n

/-- Run `x` with room to read and check a large entry, and with more where the
    file asks for more. A limit of 0 is none. The options of the file are as
    they were afterwards. `serial` checks one declaration after another:
    several of a large entry at once take several times the memory. -/
def withRoom {α : Type} (x : CommandElabM α) (serial := false) : CommandElabM α := do
  let atLeast (given least : Nat) := if given == 0 then 0 else max given least
  let room (o : Options) :=
    let o := maxRecDepth.set o (atLeast (maxRecDepth.get o) 16000)
    let o := maxHeartbeats.set o (atLeast (maxHeartbeats.get o) 4000000)
    if serial then Elab.async.set o false else o
  let depth := (← get).maxRecDepth
  modify fun s => {s with maxRecDepth := atLeast depth 16000}
  try withScope (fun s => {s with opts := room s.opts}) x
  finally modify fun s => {s with maxRecDepth := depth}

/-- Where `c` is declared, for an error. -/
private def declared (c : Name) : MetaM MessageData := do
  let line ← match ← findDeclarationRanges? c with
    | some r => pure m!":{r.range.pos.line}"
    | none => pure m!""
  let env ← getEnv
  let some i := env.getModuleIdxFor? c | return m!" (this file{line})"
  let file := env.header.moduleNames[i.toNat]!
  if [`Tarn,`Init,`Std,`Lean].contains file.getRoot then return m!""
  return m!" ({file}{line})"

-- An atom carries the underlying Nat in Reading. Keep the U256 constructor
-- only until its projection or the next checked arithmetic action.
private def taggedWord (x : Nat) : U256 := Word256.ofNat x

private partial def scalarArg (e : Expr) : Expr :=
  -- A typed slot can feed a mask or comparison inside a mapping/event.
  -- Strip tags there too. The reader equation checks the recovered expression.
  let e := e.consumeMData.replace fun t =>
    if t.isAppOfArity ``Word256.val 2 && t.appArg!.consumeMData.isAppOfArity ``taggedWord 1 then
      some t.appArg!.consumeMData.appArg!
    else none
  let whole := e
  let e := if e.isAppOf ``Word256.val then e.appArg!.consumeMData else e
  -- A word that pure arithmetic made, with its bound.
  if e.isAppOfArity ``Word256.mk 3 then scalarArg (e.getArg! 1) else
  if e.isConstOf ``U256.max then mkRawNatLit U256.max.val
  else if e.isAppOfArity ``U256.field 3 then
    mkApp2 (mkConst ``wand) (mkApp2 (mkConst ``wshr) (e.getArg! 0) (scalarArg e.appArg!)) (e.getArg! 1)
  else if e.isAppOf ``taggedWord then e.appArg!
  -- A literal is its number, and a named word stays the number it names.
  else if e.isAppOfArity ``OfNat.ofNat 3 && whole.isAppOf ``Word256.val then
    match (e.getArg! 1).rawNatLit? with
    | some n => mkRawNatLit (n % 2^256)
    | none => whole
  else if e.isConst then whole
  else e

private def taggedCont (k : Expr) : Expr :=
  .lam `x (mkConst ``Nat) (k.beta #[mkApp (mkConst ``taggedWord) (.bvar 0)]) .default

private partial def txWords (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.isAppOf ``List.nil then return #[]
  unless e.isAppOf ``List.cons do throwError "expected a literal list of symbolic words"
  return #[scalarArg e.appFn!.appArg!] ++ (← txWords e.appArg!)

-- Only expose wrappers that reduce in one step to a known primitive.
private def primitive (a : Expr) : MetaM Expr := do
  if let some b ← unfoldDefinition? a then
    if b.isAppOf ``mappingSlot || b.isAppOf ``logWord then return b
  return a

-- The words of a loop's state, and a state of the words given.
private partial def stateWords (type a : Expr) : MetaM (Array Expr) := do
  let type ← whnfR type
  if type.isAppOf ``PUnit then return #[]
  if ← isDefEq type (mkConst ``U256) then return #[scalarArg (mkApp2 (mkConst ``Word256.val) (type.getArg! 0) a)]
  unless type.isAppOfArity ``Prod 2 do
    throwError "a loop carries U256, Address, Bool, Bytes32 and signed values, not {type}"
  let part (i : Nat) := if a.isAppOfArity ``Prod.mk 4 then a.getArg! (2+i) else .proj ``Prod i a
  return (← stateWords (type.getArg! 0) (part 0)) ++ (← stateWords (type.getArg! 1) (part 1))

private partial def stateSize (type : Expr) : MetaM Nat := do
  let type ← whnfR type
  if type.isAppOfArity ``Prod 2 then return (← stateSize (type.getArg! 0)) + (← stateSize type.appArg!)
  return if type.isAppOf ``PUnit then 0 else 1

private partial def stateOf (type : Expr) (xs : List Expr) : MetaM Expr := do
  let type ← whnfR type
  if type.isAppOf ``PUnit then return mkConst ``PUnit.unit type.getAppFn.constLevels!
  if type.isAppOfArity ``Prod 2 then
    let n ← stateSize (type.getArg! 0)
    return mkAppN (mkConst ``Prod.mk type.getAppFn.constLevels!)
      #[type.getArg! 0,type.getArg! 1,← stateOf (type.getArg! 0) (xs.take n),← stateOf (type.getArg! 1) (xs.drop n)]
  let [x] := xs | throwError "expected one word of a loop state"
  return mkApp (mkConst ``taggedWord) x

/-- A state of U256 words. -/
private partial def stateFrom (type : Expr) (xs : List Expr) : MetaM Expr := do
  let type ← whnfR type
  if type.isAppOf ``PUnit then return mkConst ``PUnit.unit type.getAppFn.constLevels!
  if type.isAppOfArity ``Prod 2 then
    let n ← stateSize (type.getArg! 0)
    return mkAppN (mkConst ``Prod.mk type.getAppFn.constLevels!)
      #[type.getArg! 0,type.getArg! 1,← stateFrom (type.getArg! 0) (xs.take n),← stateFrom (type.getArg! 1) (xs.drop n)]
  let [x] := xs | throwError "expected one word of a loop state"
  return x

/-- The parts of a pair that is written out. -/
private partial def unpaired (e : Expr) : Expr :=
  e.replace fun e =>
    let part (p : Expr) (i : Nat) :=
      let p := match p.consumeMData with
        | .proj .. => unpaired p
        | p => if p.isAppOfArity ``Prod.fst 3 || p.isAppOfArity ``Prod.snd 3 then unpaired p else p
      if p.isAppOfArity ``Prod.mk 4 then some (unpaired (p.getArg! (2+i))) else none
    match e with
    | .proj ``Prod i p => part p i
    | _ => if e.isAppOfArity ``Prod.fst 3 then part e.appArg! 0
      else if e.isAppOfArity ``Prod.snd 3 then part e.appArg! 1 else none

/-- `f` of a state that is written out, with its parts taken. -/
private def onState (f : Expr) (args : Array Expr) : Expr :=
  unpaired (f.beta args)

/-! ### Conditions

`Core.req` takes a Bool and `if` a Prop. Both are read as tests of words. -/

/-- The proposition a flag decides, its instance and why. -/
private partial def flagOf (b : Expr) : MetaM (Expr × Expr × Expr) := do
  let b := b.consumeMData
  if b.isAppOfArity ``Decidable.decide 2 && !(b.getArg! 0).getAppArgs.contains (mkConst ``Bool) then
    return (b.getArg! 0,b.appArg!,← mkEqRefl b)
  if b.isAppOfArity ``Bool.not 1 then
    let (p,i,h) ← flagOf b.appArg!
    return (mkNot p,mkApp2 (mkConst ``instDecidableNot) p i,mkApp4 (mkConst ``Link.flag_not) b.appArg! p i h)
  if b.isAppOfArity ``Bool.or 2 || b.isAppOfArity ``Bool.and 2 then
    let (p,i,h) ← flagOf (b.getArg! 0)
    let (q,j,g) ← flagOf b.appArg!
    let args := #[b.getArg! 0,b.appArg!,p,q,i,j,h,g]
    if b.isAppOf ``Bool.or then
      return (mkOr p q,mkApp4 (mkConst ``instDecidableOr) p q i j,mkAppN (mkConst ``Link.flag_or) args)
    return (mkAnd p q,mkApp4 (mkConst ``instDecidableAnd) p q i j,mkAppN (mkConst ``Link.flag_and) args)
  throwError "a condition compares words, or joins such tests with `!`, `||` and `&&`, not {b}"

/-- The flag in `b = true`. -/
private def isFlag? (p : Expr) : Option Expr :=
  if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool && p.appArg!.isConstOf ``Bool.true then
    some (p.getArg! 1) else none

/-- A condition as the common reader takes it, without the tags of words. -/
private partial def condition (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  if let some b := isFlag? p then return ← condition (← flagOf b).1
  if p.isAppOfArity ``Not 1 then return mkNot (← condition p.appArg!)
  if p.isAppOfArity ``Or 2 then return mkOr (← condition (p.getArg! 0)) (← condition p.appArg!)
  if p.isAppOfArity ``And 2 then return mkAnd (← condition (p.getArg! 0)) (← condition p.appArg!)
  if [``Eq,``Ne,``LT.lt,``LE.le,``GT.gt,``GE.ge].any p.isAppOf then
    return mkApp2 p.appFn!.appFn! (scalarArg p.appFn!.appArg!) (scalarArg p.appArg!)
  return p

/-- Whether `e` is a zero as it stands. A word that depends on the call is not
    unfolded to find out: that takes time in the size of its tree. -/
private def isZero (e : Expr) : MetaM Bool := do
  if e.hasFVar || e.hasLooseBVars then return false
  isDefEq e (mkRawNatLit 0)

/-- The same condition as a `Link.Test`, which holds where it does by
    unfolding. -/
private partial def testOf (p : Expr) : MetaM Expr := do
  let p := p.consumeMData
  let join (c : Name) (a b : Expr) := mkApp2 (mkConst c) a b
  let same : MetaM Expr := do
    if ← isZero p.appArg! then return mkApp (mkConst ``Link.Test.zero) p.appFn!.appArg!
    return join ``Link.Test.eq p.appFn!.appArg! p.appArg!
  if p.isAppOfArity ``Not 1 then return mkApp (mkConst ``Link.Test.not) (← testOf p.appArg!)
  if p.isAppOfArity ``Or 2 then return join ``Link.Test.or (← testOf (p.getArg! 0)) (← testOf p.appArg!)
  if p.isAppOfArity ``And 2 then return join ``Link.Test.and (← testOf (p.getArg! 0)) (← testOf p.appArg!)
  if p.isAppOfArity ``Eq 3 then return ← same
  if p.isAppOfArity ``Ne 3 then return mkApp (mkConst ``Link.Test.not) (← same)
  if p.isAppOfArity ``LT.lt 4 then return join ``Link.Test.lt (p.getArg! 2) p.appArg!
  if p.isAppOfArity ``LE.le 4 then return join ``Link.Test.le (p.getArg! 2) p.appArg!
  if p.isAppOfArity ``GT.gt 4 then return join ``Link.Test.lt p.appArg! (p.getArg! 2)
  if p.isAppOfArity ``GE.ge 4 then return join ``Link.Test.le p.appArg! (p.getArg! 2)
  throwError "no rule for the condition {p}"

private def testProof (p t step : Expr) : MetaM Expr :=
  mkExpectedTypeHint step (mkApp2 (mkConst ``Iff) p (mkApp (mkConst ``Link.Test.holds) t))

-- A name for what the exporter knows and the pinned `Effect` does not.
private def marked (n : Nat) (args : Array Expr) (k : Expr) : Option ActionHead :=
  some (.bind ``Effect.log (#[mkRawNatLit n] ++ args) k)

/-- The entries of a table of constants, a list that is written out or one that
    comes to that. -/
private partial def entries (e : Expr) (found : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← withTransparency .all (whnf e)
  if e.isAppOf ``List.nil then return found
  unless e.isAppOf ``List.cons do throwError "a table of constants has its entries written out, as `table!` does"
  let x ← withTransparency .all (whnf e.appFn!.appArg!)
  let some n := x.rawNatLit? | throwError "a table of constants has an entry that is no number"
  entries e.appArg! (found.push (mkRawNatLit n))

private partial def hashArgs (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  if e.isAppOf ``List.nil then return #[]
  unless e.isAppOf ``List.cons do throwError "expected a literal list of the parts of a hash"
  let part ← whnfR e.appFn!.appArg!
  let cut ← whnfR part.appArg!
  unless part.isAppOf ``Prod.mk && cut.isAppOf ``Prod.mk do throwError "expected (word, first byte, length)"
  let word := unpaired part.appFn!.appArg!
  let word ← if word.isAppOf ``Surface.BytesN.word then whnfR word else pure word
  return #[scalarArg word,cut.appFn!.appArg!,cut.appArg!] ++ (← hashArgs e.appArg!)

/-! ### Bytes

What a source hashes, logs, sends or returns as bytes, as the words and pieces
of an open buffer. The same function reads it for the graph, where bytes of
the calldata are `DAG.copied`, and with its proof for the equation. -/

/-- A part of some bytes: the constructor of `Link.Bit` and its operands. -/
private structure Part where
  kind : Name
  args : Array Expr

private def Part.words (p : Part) : Bool := p.kind == ``Link.Bit.word
private def Part.expr (p : Part) : Expr := mkAppN (mkConst p.kind) p.args
private def partList (ps : List Part) : Expr :=
  let type := mkConst ``Link.Bit
  ps.foldr (fun p xs => mkApp3 (mkConst ``List.cons [0]) type p.expr xs) (mkApp (mkConst ``List.nil [0]) type)
private def natList (xs : List Expr) : Expr :=
  let nat := mkConst ``Nat
  xs.foldr (fun x xs => mkApp3 (mkConst ``List.cons [0]) nat x xs) (mkApp (mkConst ``List.nil [0]) nat)

/-- Where the calldata is and what is known of lengths. None for the graph. -/
private structure Proving where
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

private def appended (a b : Expr) : Expr :=
  let type := toTypeExpr (List Nat)
  mkAppN (mkConst ``HAppend.hAppend [0,0,0]) #[type,type,type,mkApp2 (mkConst ``instHAppendOfAppend [0]) type
    (mkApp (mkConst ``List.instAppend [0]) (mkConst ``Nat)),a,b]

private def append? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``HAppend.hAppend 6 || e.isAppOfArity ``Append.append 4 || e.isAppOfArity ``List.append 3 then
    some (e.appFn!.appArg!.consumeMData,e.appArg!.consumeMData) else none

/-- `from` and how many of the calldata, or for the graph what stands for it. -/
private def copy? (e : Expr) : Option (Expr × Expr) :=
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
private def thrown? (e : Expr) : Option Expr :=
  if e.isAppOf ``throw || e.isAppOf ``MonadExceptOf.throw then
    let x := e.appArg!.consumeMData
    if [``HAppend.hAppend,``Append.append,``wordsBytes,``encoded,``replyBytes,``DAG.echoed,``Tarn.bytesOf,``bytesAt,``DAG.copied].any x.isAppOf then
      some x else none
  else none

private def nameOf (e : Expr) : MessageData := m!"{e.replace fun t => (copy? t).map fun _ => mkConst `«the bytes of an argument»}"

/-- How many bytes a part has where that is a number. -/
private def Part.fixed (p : Part) : Option Nat :=
  if p.words then some 32 else if p.kind == ``Link.Bit.part then p.args[0]!.nat? <|> p.args[0]!.rawNatLit? else none
private def Part.held (p : Part) : Bool := p.kind == ``Link.Bit.held
private def Part.reply (p : Part) : Bool := p.kind == ``Link.Bit.reply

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
private def bytesOf? (ws : Expr) : MetaM (Option Expr) := do
  (← getLCtx).findDeclRevM? fun d => do
    let some (_,bs,l) := (← instantiateMVars d.type).eq? | return none
    return if bs.getAppFn.isFVar && l.isAppOfArity ``wordsBytes 1 && l.appArg! == ws then some d.toExpr else none

/-- What the reader puts for a list that a loop writes. -/
private def isList (e : Expr) : Bool := e.isConstOf ``DAG.growing || e.isConstOf ``DAG.heaped ||
  e.isAppOfArity ``DAG.listed 1 || e.isAppOfArity ``DAG.held 2

private def held (kind : Nat) (list : Expr) : Expr :=
  mkApp2 (mkConst ``DAG.held) (mkRawNatLit kind) list

private def payload (list : Expr) : Expr :=
  if list.isAppOf ``DAG.held then list.appArg! else list

/-- List `m` as it is later, where the first of its loop is `list` then. -/
private def again (m list : Expr) : Expr :=
  if m.isAppOf ``DAG.held then .app m.appFn! list else list

/-- What stands for each list of a loop with so many, all of them `list`. -/
private def markers (count : Nat) (list : Expr) : List Expr :=
  if count == 2 then [held 3 list,held 6 list] else [held 3 list]

private def hasList_ (e : Expr) : Bool := (e.find? isList).isSome

/-- What the reader puts for a table, with the word that has its size. -/
private def isTable (e : Expr) : Bool := e.isAppOfArity ``DAG.table 2 || e.isAppOfArity ``DAG.filling 2
private def hasTable (e : Expr) : Bool := (e.find? isTable).isSome

/-- The size and the words of a table as the graph has them. -/
private def sized (e : Expr) : Expr := e.replace fun t =>
  if t.isAppOfArity ``Array.size 2 && isTable t.appArg! then some t.appArg!.appArg!
  else if t.isAppOfArity ``Link.cells 1 && isTable t.appArg! then
    some (mkApp2 (mkConst ``DAG.held) (t.appArg!.getArg! 0) (mkApp (mkConst ``DAG.listed) t.appArg!.appArg!))
  else none

private def wordAsNat (x : Expr) : Expr := mkApp2 (mkConst ``Word256.val) (mkConst ``Domain.uint) x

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
private def lengths (p : Option Proving) (e : Expr) : MetaM (Expr × Option Expr) := do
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
private partial def fixedParts (e : Expr) : MetaM (List (Nat × Expr)) := do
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
private def layBytes (p : Option Proving) (e : Expr) : MetaM (Option Expr × List Expr × List Part × Option (Expr × Expr)) := do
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
private def listKind (list : Expr) : Nat :=
  if list.isAppOf ``DAG.held then (list.getArg! 0).rawNatLit?.get!
  else 3

/-- Bytes as the exporter takes them: their shape and its operands. -/
private def bytesShape (e : Expr) : MetaM (List Nat × Array Expr) := do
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
private def bytesHead (who : Nat) (own : Array Expr) (e k : Expr) : MetaM (Option ActionHead) := do
  let (shape,xs) ← bytesShape e
  return marked DAG.bytesCount (#[mkRawNatLit who,mkRawNatLit own.size] ++ (shape.map mkRawNatLit).toArray ++ own.map scalarArg ++ xs) k

/-- Bytes whose number the source fixes: the selector, the words, the pieces
    behind them, and of each part its word, its first byte and how many. None
    where a piece has over 32 bytes, which no part of one word is. -/
private def fixedBytes? (e : Expr) : MetaM (Option (Option Expr × List Expr × List Part × List (Expr × Nat × Nat))) := do
  let (sel,xs,ps,_) ← layBytes none e
  if sel.isNone && xs.isEmpty && ps.isEmpty then return none
  let some cuts := ps.mapM fun p => (p.fixed.filter (· ≤ 32)).map fun n => (p.args.back!,32-n,n) | return none
  if sel.toList.length + xs.length + cuts.length > 7 then return none
  return some (sel,xs,ps,(sel.map (·,28,4)).toList ++ xs.map (·,0,32) ++ cuts)

private def fullReply (a : Expr) : Bool :=
  a.isAppOfArity ``Tx.precompileReply 2 || a.isAppOfArity ``Tx.precompileSliceReply 3

private def usesReply (e : Expr) : Bool := (e.find? (·.isConstOf ``DAG.latest)).isSome

-- After another call the return buffer holds another reply.
private def forget (k : Expr) : MetaM Unit := do
  if usesReply k then throwError "a reply is read after another call replaced it"

private def isReply (e : Expr) : MetaM Unit := do
  unless e.consumeMData.isConstOf ``DAG.latest do throwError "expected the reply of the last call, not {e}"

/-- Whether a call's input has a form of its own, with no buffer. -/
private def plainInput (e : Expr) : Bool :=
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

private def askHead (q input k : Expr) : MetaM (Option ActionHead) := do
  let kinds := #[``DAG.Ask.call,``DAG.Ask.callcode,``DAG.Ask.delegate,``DAG.Ask.static]
  let some kind := kinds.findIdx? q.isAppOf | throwError "unsupported call {q}"
  forget k
  let k := .lam `status (mkConst ``Nat) (k.beta #[.bvar 0,mkConst ``DAG.latest]) .default
  unless plainInput input do return ← bytesHead (kind+2) q.getAppArgs input k
  let (form,xs) ← askInput input
  return marked DAG.askCount (#[mkRawNatLit kind,mkRawNatLit form] ++ q.getAppArgs.map scalarArg ++ xs) k

-- A creation and its form. The image is no operand, as for `deploy`: its
-- definition goes into the equation and its length into the layout.
private def madeHead (value salt init k : Expr) : MetaM (Option ActionHead) := do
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
private partial def probeHead (p ws len k : Expr) : MetaM ActionHead := do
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
private def copyHead (a off n k : Expr) : MetaM ActionHead := do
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
private def sum? (a : Expr) : Option (Bool × Bool × Expr × Expr) := do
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

/-! ### A revert with no data

The graph has it as what a guard does where its test fails. So a source that
ends in one elsewhere is read as the guard that does the same, and linked by
one of these. -/

/-- Whether `e` is `throw []`, whatever would follow it. -/
private partial def refuses (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Bind.bind 6 then refuses (e.getArg! 4)
  else (e.isAppOf ``throw || e.isAppOf ``MonadExceptOf.throw) && e.appArg!.consumeMData.isAppOf ``List.nil

private theorem turned {p q : Prop} [Decidable p] [Decidable q] (is : q ↔ ¬ p) {a b : Link.Entry} (no : a = throw [])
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
private def guarding (e : Expr) : MetaM (Option (Expr × Expr)) := do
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

private def hashed? (a : Expr) : Option Expr :=
  if a.isAppOfArity ``View.toTx 2 && a.appArg!.consumeMData.isAppOfArity ``hashBytes 1 then some a.appArg!.consumeMData.appArg! else none

/-- The words of a loop's state whose last part is a list or two, and how
    many. -/
private def listed? (type : Expr) : MetaM (Option (Expr × Nat)) := do
  let type ← whnfR type
  unless type.isAppOfArity ``Prod 2 do return none
  let list ← whnfR type.appArg!
  if list.isAppOf ``List then return some (type.getArg! 0,1)
  unless list.isAppOfArity ``Prod 2 do return none
  return if (← whnfR (list.getArg! 0)).isAppOf ``List && (← whnfR list.appArg!).isAppOf ``List then some (type.getArg! 0,2) else none

private def pairOfTables (type : Expr) :=
  type.isAppOfArity ``Prod 2 && (type.getArg! 0).isAppOf ``Array && type.appArg!.isAppOf ``Array

/-- The words preceding one or two tables. -/
private def tabled? (type : Expr) : MetaM (Option Expr) := do
  let type ← whnfR type
  unless type.isAppOfArity ``Prod 2 do return none
  let last ← whnfR type.appArg!
  return if last.isAppOf ``Array || pairOfTables last then some (type.getArg! 0) else none

private def isEmptyTable (e : Expr) : MetaM Bool := do
  isDefEqGuarded e (toTypeEmpty)
where toTypeEmpty : Expr := mkApp (mkConst ``Array.empty [0]) (mkConst ``U256)

private def partOf (a : Expr) (i : Nat) : Expr :=
  if a.isAppOfArity ``Prod.mk 4 then (a.getArg! (2+i)).consumeMData else .proj ``Prod i a

/-- The lists behind the words of `a`, a state as `listed?` says. -/
private def listsOf (a : Expr) (count : Nat) : List Expr :=
  let l := partOf a 1
  if count == 2 then [partOf l 0,partOf l 1] else [l]

/-- The type of so many lists, and what has these. -/
private def listType (count : Nat) : Expr :=
  let list := toTypeExpr (List Nat)
  if count == 2 then mkApp2 (mkConst ``Prod [0,0]) list list else list
private def bothLists : List Expr → Expr
  | [a,b] => mkApp4 (mkConst ``Prod.mk [0,0]) (toTypeExpr (List Nat)) (toTypeExpr (List Nat)) a b
  | as => as.headD default

private theorem adds_none (ws : List Nat) : ws = ws ++ [] := (List.append_nil ws).symm
private theorem adds_more {a ws xs : List Nat} (b : List Nat) (h : a = ws ++ xs) : a ++ b = ws ++ (xs ++ b) := by
  rw [h,List.append_assoc]

/-- The list that `e` goes on with, if it is one that a loop writes. -/
private def marked? (e : Expr) : Option Expr := (unpaired e).find? isList

/-- The words that `e` has behind `list`, and why it is that, or its words alone
    where it does not start with `list`. -/
private partial def added (list e : Expr) : MetaM (List Expr × Option Expr) := do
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
private theorem left_early {σ : Type} [Carried σ] (cd : TxCall) (s : Own) (n : Nat) (init : σ)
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
private def breaks (turn : Expr) : Bool := (turn.findExt? fun e =>
  if e.isConstOf ``ForInStep.done then .found else if e.isAppOfArity ``ForIn.forIn 8 then .done else .visit).isSome

/-- Only top-level components are carried. A list of numbers or the
    width parameter of a signed word is not a natural-number lane. -/
private partial def component (p : Expr → Bool) (ty : Expr) : Bool :=
  if ty.isAppOfArity ``Prod 2 then component p (ty.getArg! 0) || component p ty.appArg!
  else p ty

/-- A counted loop with a `break` and a list, natural numbers or an outer loop,
    in its own form: what follows it is there once, outside of its turns. The
    rest are `Link.range`'s. -/
private def leaves (e : Expr) (lifted := false) : MetaM (Option Simp.Result) := do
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

private def noTable : String := "an element is read or written of an array that no loop made, or of a table as it was before a write. Start with `let mut t : Array U256 := #[]` and add one element in each turn, `t := t.push x`"

private def txHead (e : Expr) : MetaM (Option ActionHead) := do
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
private def numberOf? (p : Expr) : Option Nat := do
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
private partial def readArms (fault : IO.Ref (Array Nat)) (call : Expr) : ReadM Expr := do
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
    set parent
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
    set parent
    let no ← readArms fault body.appArg!
    let slot := parent.depth
    let count ← stateSize type
    set {parent with depth := slot + count}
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
      set parent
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
    set parent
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

/-- Keep long chains of actions and their literal lists out of the
    enclosing declaration. The named fragments are ordinary definitions,
    so the action proof still reduces the exact tree returned by the reader. -/
private def chunkArms (name : Name) (tree : Expr) : MetaM Expr := do
  let tree := ShareCommon.shareCommon' tree
  let size ← tree.numObjs
  if size < 8192 then return tree
  -- The compiler visits a shared operand at each use. Count both
  -- edges, while computing the weight of each subterm only once.
  let costs ← IO.mkRef ({} : Std.HashMap Expr Nat)
  let index ← IO.mkRef 0
  let result ← withAtLeastMaxRecDepth size <| Core.transform tree (post := fun e => do
    unless e.isApp do return .done e
    let seen ← costs.get
    let weight := e.getAppArgs.foldl (fun n x => n + seen.getD x 0) 1
    if weight ≥ 512 && !e.hasFVar && !e.hasLooseBVars && !e.hasMVar then
      if let some ctor := e.getAppFn.constName? then
        if let some (.ctorInfo info) := (← getEnv).find? ctor then
          if e.getAppNumArgs == info.numParams + info.numFields then
            let type ← inferType e
            let i ← index.get
            let part := name ++ `arms ++ Name.mkSimple s!"part{i}"
            let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) e + 1)
            addAndCompile (.defnDecl {name := part, levelParams := [], type, value := e, hints, safety := .safe})
            index.set (i+1)
            return .done (mkConst part)
    costs.modify (·.insert e weight)
    return .done e)
  let root := name ++ `arms ++ `tree
  let value := ShareCommon.shareCommon' result
  let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
  withAtLeastMaxRecDepth size <|
    addAndCompile (.defnDecl {name := root, levelParams := [], type := mkConst ``DAG.Arms, value, hints, safety := .safe})
  return mkConst root

/-- The arms of `f`. An error in the arm of a selector stands at its method. -/
elab "ordered_ap% " f:ident " [" doors:(num ident),* "]" : term => withCurrHeartbeats do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let fault ← IO.mkRef #[]
  -- A constructor also takes its image and its arguments. Neither may
  -- reach the graph except as the operand of a read of the code.
  forallTelescope (← getConstInfo name).type fun xs _ => do
    let whole := (readArms fault (mkAppN (mkConst name) xs)).run
      {imperative := true, action? := some txHead, path := #[name]}
    let (tree, _) ← try whole catch e =>
        let doors := doors.getElems.map (·.raw)
        let door? (n : Nat) := doors.find? (·[0].isNatLit? == some n)
        let met ← fault.get
        let some at_ := if doors.size == 1 then doors[0]? else met.reverse.findSome? door? | throw e
        throwErrorAt at_[1] e.toMessageData
    if tree.hasAnyFVar (fun x => xs.contains (.fvar x)) then
      throwError "the constructor uses its bytes other than through codeArg and deploy"
    chunkArms name tree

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
private partial def copiesIn (bits : Expr) : List Expr :=
  if bits.isAppOfArity ``Link.Bit.reply 3 then [bits.appArg!]
  else if bits.isApp then copiesIn bits.appFn! ++ copiesIn bits.appArg! else []

/-- What is handed over with the words `lead`. -/
private def builtBytes (v e lead : Expr) : Expr :=
  appended (mkApp2 (mkConst ``DAG.Lead.bytes) (mkApp v e).headBeta lead) (mkApp (mkConst ``DAG.contents) e)

/-- Where the graph's run is at its next test or call: the step there with what
    it takes, how to go on from it, the run and, if words were read before
    it, why the run is the same. -/
private structure Step where
  step : Name
  all : Array Expr
  go : Expr → Expr → Expr → Expr → Expr
  run : Expr
  same : Option Expr := none

private def eqTrans (a b c h g : Expr) : Expr := mkAppN (mkConst ``Eq.trans [1]) #[mkConst ``Run,a,b,c,h,g]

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
private theorem past_branch (i a b) : (DAG.Flow.branch i a b .pass).eval v cd ex k e s =
    if v e i = 0 then b.eval v cd ex k e s else a.eval v cd ex k e s := rfl
/-- By `rfl` where it is used the kernel would unfold the turn, and follow both
    ways of each join in it to the end of the turn. -/
private theorem past_loop (h b p) : (DAG.Flow.loop h b p).eval v cd ex k e s =
    h.eval v (DAG.Flow.eval v cd ex b) (DAG.Flow.eval v cd ex p k) e s := rfl
private theorem past_choose (i a b) : (DAG.Flow.choose i a b).eval v cd ex k e s =
    if v e i = 0 then b.eval v cd ex k e s else a.eval v cd ex k e s := rfl
private theorem past_require (i bs p) : (DAG.Flow.require i bs p).eval v cd ex k e s =
    if v e i = 0 then .reverts bs else p.eval v cd ex k e s := rfl
-- The same in an open buffer.
private theorem past_fork (i a b) : (DAG.Grow.fork i a b).eval v cd ex k e s =
    if v e i = 0 then b.eval v cd ex k e s else a.eval v cd ex k e s := rfl
private theorem past_need (i bs p) : (DAG.Grow.require i bs p).eval v cd ex k e s =
    if v e i = 0 then .reverts bs else p.eval v cd ex k e s := rfl
private theorem past_hash (e2 : Kernel.Env) (x y b l j p)
    (h : ∀ k : DAG.Tail, b.eval v cd ex k (DAG.fill e []) s = k e2 s) :
    (DAG.Flow.built x y b l (.hash j) p).eval v cd ex k e s =
      p.eval v cd ex k (DAG.refill (DAG.bindWord e2 j (cd.chain.hash (l.bytes (v e2) ++ DAG.contents e2) % W)) e.arr) s := h _

/-! After a loop that writes a list the run is one of the steps of an open
buffer, whose end is this. `e0` is from before the buffer was opened. -/

private def closes (l : DAG.Lead) (o : DAG.Out) (p : DAG.Flow) (e0 : Kernel.Env) : DAG.Tail :=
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
private def closesUpper (l : DAG.Lead) (o : DAG.Out) (p : DAG.Grow) : DAG.Tail :=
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
private def evalOf (p : Expr) : Expr :=
  mkConst (if p.getAppFn.constName?.any (``DAG.Grow).isPrefixOf then ``DAG.Grow.eval else ``DAG.Flow.eval)

/-- The graph's run `t` at its next test or call. `Flow.eval` is stepped here
    and not by `whnf`, which loses the sharing of the words. With `ends`
    it stops at the end of an arm too, and with `loops` where a buffer opens
    for a loop. -/
private partial def stepRun (t : Expr) (ends := false) (loops := false) : MetaM (Option Step) := do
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
private def nextTest (t : Expr) : MetaM (Option (Expr × Expr)) := do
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
private def afterCall (t d a s : Expr) : MetaM (Option Expr) := do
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
private def hoist (name : Name) (type h : Expr) : MetaM Expr := do
  let c ← Closure.mkValueTypeClosure (← instantiateMVars type) (← instantiateMVars h) (zetaDelta := false)
  let (type,value) := ShareCommon.shareCommon' (c.type,c.value)
  let decl := {name, levelParams := c.levelParams.toList, type, value}
  Meta.resetCache
  if let some e ← addWithin (.thmDecl decl) then throw e
  return mkAppN (mkConst name c.levelArgs.toList) c.exprArgs

/-- The first name after `base` that nothing has. -/
private def unused (base : Name) : MetaM Name := do
  let env ← getEnv
  let mut i := 1
  while env.contains (base.appendIndexAfter i) do i := i + 1
  return base.appendIndexAfter i

/-- `base`, or the first name after it that nothing has: two methods of a
    table can have the same name in two namespaces. -/
private def free (base : Name) : MetaM Name := do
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

private partial def agreeRun (nodes : Array Kernel.Node) (base : Name) (lhs rhs : Expr) : MetaM Expr := do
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
private structure Track where
  run : Expr
  count : Nat := 0
  part : Name
  doors : Array Door := #[]
  /-- The joins around here: what stands for the rest of each, and why. -/
  joins : List (Expr × Expr) := []
  /-- Whether the source has a join. The run is then followed everywhere. -/
  whole : Bool := false

private def Track.door? (t : Track) (p : Expr) : Option Door := do
  let n ← numberOf? p
  t.doors.find? (·.selector == n)

/-- The step that the graph's run is at, if it is followed everywhere. -/
private def Track.here (t : Option Track) (c : Name) : MetaM (Option (Track × Array Expr)) := do
  let some t := t | return none
  unless t.whole do return none
  let some {step := d, all, ..} ← stepRun t.run | throwError "the graph ends before the source, which goes on with {c}"
  unless d == c do throwError "the graph has {d} where the source has {c}"
  return some (t,all)

/-- The run `all` goes on with `p`, after a step that wrote `d` to the return
    buffer or none. -/
private def goOn (all : Array Expr) (p e s : Expr) (d : Option Expr := none) : Expr :=
  let ex := match d with
    | none => all[2]!
    | some d => mkApp3 (mkConst ``Extra.mk) d (mkApp (mkConst ``Extra.image) all[2]!) (mkApp (mkConst ``Extra.args) all[2]!)
  mkAppN (evalOf p) #[all[0]!,all[1]!,ex,p,all[3]!,e,s]

/-- `v` of `⟨v,_⟩.val`. -/
private partial def value? : Expr → Option Expr
  | .app (.app (.const ``Word256.val _) _) (.app (.app (.app (.const ``Word256.mk _) _) v) _) => some (v.replace value?)
  | _ => none

/-- `j x cd s` as the run `t` of its graph, at the end of an arm. `h` says
    that it is what follows any words like those of `x`. -/
private def arrived (h x s t : Expr) : MetaM Expr := do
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
private def bytesProof (views : List (Expr × Expr)) (cd e : Expr) : MetaM (Expr × Expr) := do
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
private structure Table where
  xs : Expr
  size : Expr
  is : Expr
  len : Expr

/-- A list that a loop writes, while the bytes of the graph lie open. -/
private structure Listed where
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
private structure Writes where
  base : Nat
  carries : Bool
  upper : Option (Nat × Nat) := none
  swap : Bool := false
  on : Option Nat := none

/-- The loops that are not linked yet, in order, and the lists that lie open,
    the upper one first. -/
private structure Lists where
  nodes : Array Kernel.Node
  part : Name
  loops : IO.Ref (List Writes)
  now : List Listed := []
  /-- The scalar turn for which the stack already has fresh names. -/
  abstracted : Option Expr := none
  /-- Equalities for the unchanged regions of enclosing scalar loops. -/
  frames : List Expr := []

/-- Transport the byte equations of each live region into a child loop. -/
private def suspendedLists (suspended : List Listed) (us below : Expr) (skip : Option Nat := none) : MetaM (List Listed) := do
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
private def freeIn (e : Expr) : FVarIdSet := (collectFVars {} e).fvarSet

/-- Whether `e` has the list, and not only how many words it has. -/
private def Listed.used (l : Listed) (e : Expr) : Bool :=
  let id := l.ws.fvarId!
  let free := freeIn e
  l.table.any (free.contains ·.xs.fvarId!) || free.contains id &&
    (freeIn (e.replace fun t =>
      if t.isAppOfArity ``List.length 2 && t.appArg! == l.ws then some (mkRawNatLit 0)
      else none)).contains id

/-- The lists before `e`. One that nothing uses any more is closed. -/
private def Lists.before (l : Lists) (e : Expr) : Lists :=
  let once := Thunk.mk fun _ => unpaired e
  -- Only the exposed prefix can be popped. A dead region below a
  -- live one still occupies its slot in that region's saved stack.
  {l with now := l.now.dropWhile fun x => !(x.apart || x.used e && x.used once.get)}

/-- The lists in the two arms of an `if`, as the exporter has them: one arm
    hands the lists over for the last time. -/
private def Lists.arms (l : Lists) (yes no : Expr) : Lists × Lists :=
  let on (b : Bool) := {l with now := l.now.map fun x => {x with apart := x.apart || b}}
  let used (e : Expr) := (l.now.filter (·.used e)).length
  let first := used yes != 0 && used no ≤ used yes
  (on !first,on first)

private def Grow.lists : DAG.Grow → List Writes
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

private partial def Flow.lists : DAG.Flow → List Writes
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
private def swapped : List Writes → List Bool → List Writes
  | w::ws,swaps => if w.upper.isSome then {w with swap := swaps.headD false} :: swapped ws swaps.tail else w :: swapped ws swaps
  | [],_ => []

/-- Node `end_` and 32 bytes for each of `n` words after it. -/
private def offsetBy (end_ : Expr) (room : Nat) : Expr :=
  if room == 0 then end_ else mkApp2 (mkConst ``wadd) end_ (mkRawNatLit (32*room))

/-- The cursor after a sequence of individual writes. -/
private def later (end_ : Expr) (n : Nat) : Expr :=
  (List.range n).foldl (fun x _ => mkApp2 (mkConst ``wadd) x (mkRawNatLit 32)) end_

/-- The first of the words `ys` that a loop carries. -/
private def firstWord (ys : Expr) : MetaM Expr :=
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
private def grownTurn (now : List Listed) (e s : Expr) : MetaM Expr := do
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

private def oldTable : String := "an element of a table was written, and what follows uses the table from before that. Write `t ← Checked.set t i x`"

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
private def tableTurn (lists : Lists) (e s : Expr) : MetaM Expr := do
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
private def besideTurn? (now : List Listed) (e s : Expr) : MetaM (Option Expr) := do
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
private def lacks (ws to : Expr) (what : String) : MetaM Expr := do
  unless (freeIn to).contains ws.fvarId! do return to
  let bare := to.replaceFVar ws (natList [])
  unless ← isDefEq to bare do throwError what
  return bare
private def withoutTable (xs to : Expr) : MetaM Expr := do
  unless (freeIn to).contains xs.fvarId! do return to
  let bare := to.replaceFVar xs (mkApp (mkConst ``Array.empty [0]) (mkConst ``U256))
  unless ← isDefEq to bare do throwError "a table is read and written by index, and handed over as `encoded [.ofWords (t.toList.map (·.val))]` or its words"
  return bare
private def without (ws h : Expr) (what : String) : MetaM Expr := do
  lacks ws (unpaired (← inferType h).appArg!.headBeta) what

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

/-- Link one bind at a time. The rule's premise supplies the exact next
    expression and state. Pure reads reduce at the head only. -/
private partial def linkAction (cd hash eq : Expr) (lists : Lists) (s src : Expr) (run : Option Track := none) : MetaM Expr := do
  if let some t := run then
    if let some {run := on, same := some same, ..} ← stepRun t.run true then
      let h ← linkAction cd hash eq lists s src (some {t with run := on})
      return eqTrans (mkApp2 src cd s) on t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,on,same])
  let e := src.headBeta.consumeMData
  let lists := lists.before e
  let views := lists.now.filterMap fun l => l.indexed.map fun h => (l.ws,h)
  -- The graph's run is followed to where the source is. Each method and
  -- the rest after a write, a log and every 16 tests and calls are theorems
  -- of their own.
  let at? (t : Option Expr) (n : Nat) : Option Track := do some {← run with run := ← t, count := n}
  let next := (run.map (·.count + 1)).getD 0
  let rest (s src : Expr) (run : Option Track) (door : Option Door := none) (lists := lists) : MetaM Expr := do
    let some t := run | linkAction cd hash eq lists s src
    let t := match door with
      | some m => {t with part := m.link, doors := #[]}
      | none => t
    let located (x : MetaM Expr) : MetaM Expr := match door with
      | some m => do try x catch e => throwErrorAt m.at_ e.toMessageData
      | none => x
    located do
    let h ← linkAction cd hash eq lists s src (some t)
    unless t.count % 16 == 0 do return h
    let name ← match door with
      | some m => free m.link
      | none => unused (t.part ++ `part)
    hoist name (← mkEq (mkApp2 src cd s) t.run) h
  -- A loop that writes a list. The graph of a turn is not followed, and that of
  -- what comes after the loop only where paths meet: in the arm of a join, or
  -- if a join comes later.
  let track := run
  let opening (rest : Expr) : MetaM (Option (Track × Step)) := do
    let some t := track | return none
    unless t.whole && (!t.joins.isEmpty || (rest.find? (·.isConstOf ``Link.joined)).isSome) do return none
    return (← stepRun t.run (loops := true)).bind fun r => if r.step == ``DAG.Grow.loop then some (t,r) else none
  let after (opened : Option (Track × Step)) (i? : Option Expr) (ys bs us s : Expr) : MetaM (Option Track) := do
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
  let packedLoop (type n init turn rest : Expr) (w : Writes) : MetaM Expr := do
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
            let h ← linkAction cd hash eq {lists with now := [l]} s (turn.beta #[i,a,next])
            let to := (← inferType h).appArg!
            return (← mkLambdaFVars #[i,ys,bs,us,k,s] to,← mkLambdaFVars #[i,ys,bs,us,next,k,hk,s] h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let h ← linkAction cd hash eq {lists with now := [{l with apart := false}]} s (rest.beta #[a])
        return (← mkLambdaFVars #[ys,bs,us,s] (← inferType h).appArg!,← mkLambdaFVars #[ys,bs,us,s] h)
      return mkAppN (mkConst ``Link.packedLoop) #[type,inst,cd,s,n,partOf init 0,mkRawNatLit start,partOf init 1,turn,rest,B,R,hb,hr]
  let grownLoop (type n init turn rest : Expr) (breaks : Bool) (w : Writes) : MetaM Expr := do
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
          let h ← linkAction cd hash eq {lists with now} s (turn.beta (#[i,whole ys ws] ++ nexts))
          let to ← without ws h "a turn uses its list other than to add a word"
          if nexts.any ((freeIn to).contains ·.fvarId!) then throwError "a turn uses its list other than to add a word"
          return (← mkLambdaFVars (#[i,ys,bs,us] ++ ks ++ #[s]) to,← mkLambdaFVars (#[i,ys,ws,bs,us] ++ nexts ++ ks ++ #[hk] ++ ho ++ #[s]) h)
    let opened ← opening rest
    -- After a `break` there are as many words as turns before it.
    let counted (go : Array Expr → MetaM (Expr × Expr)) : MetaM (Expr × Expr) :=
      if breaks then withLocalDeclD `i (mkConst ``Nat) fun i => go #[i] else go #[]
    let (R,hr) ← counted fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `ws list fun ws => withLocalDeclD `bs list fun bs => withLocalDeclD `us lower fun us => do
      withLocalDeclD `is (← mkEq bs (mkApp (mkConst ``wordsBytes) ws)) fun is => do
      withLocalDeclD `len (← mkEq (mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) ws) (i[0]?.getD n)) fun len =>
      withLocalDeclD `s own fun s => do
        let now : List Listed := [{ws, bs, us, apart := false, ends := some (indexed (i[0]?.getD n),mkRawNatLit w.base)}]
        let h ← linkAction cd hash eq {lists with now} s (rest.beta #[whole ys ws]) (← after opened i[0]? ys bs us s)
        let to ← without ws h "a list that a loop wrote is only hashed, logged, sent or returned"
        return (← mkLambdaFVars (i ++ #[ys,bs,us,s]) to,← mkLambdaFVars (i ++ #[ys,ws,bs,us,is,len,s]) h)
    let h := mkAppN (mkConst (if breaks then ``Link.broken else ``Link.grown)) #[type,inst,cd,s,n,partOf init 0,turn,rest,B,R,hb,hr]
    let some (t,{run := on, same := some same, ..}) := opened | return h
    return eqTrans (mkApp2 src cd s) on t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,on,same])
  -- The same where the loop carries the end of the list, a word before its own,
  -- or those of two lists.
  let heapedLoop (type n init turn rest : Expr) (breaks : Bool) (w : Writes) : MetaM Expr := do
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
    let opened ← if w.on.isSome then pure none else opening rest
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
          let h ← linkAction cd hash eq {lists with now} s (turn.beta #[i,whole ys ws,next,out])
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
        let h ← linkAction cd hash eq {lists with now} s src (← after opened (some i) ys bs us s)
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
  let openLoop (type n init turn rest : Expr) (breaks : Bool) (words : Option Expr) : MetaM Expr := do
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
          let h ← linkAction cd hash eq {lists with now := top::below, abstracted := some src, frames} s src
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
            let h ← linkAction cd hash eq {lists with now := lists.now.map around} s (turn.beta #[i,make ys,next,out])
            let to ← checked [next,out] h none
            return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,← mkLambdaFVars #[i,ys,next,out,k,o,hn,ho,s] h)
        let (R,hr) ← withLocalDeclD `s own fun s => do
          let h ← linkAction cd hash eq lists s (rest.beta #[make ys])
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
            let h ← linkAction cd hash eq {lists with now} s (turn.beta #[i,whole ys ws,next,out])
            let to ← checked [next,out] h ws
            return (← mkLambdaFVars #[i,ys,bs',us,k,o,s] to,← mkLambdaFVars #[i,ys,ws,bs',next,out,k,o,is,hn,ho,s] h)
        let (R,hr) ← withLocalDeclD `s own fun s => do
          let src := rest.beta #[whole ys ws]
          let l' : Listed := {ws, bs := bs', us, apart := l.apart, ends}
          let now := {l' with apart := l.apart || !l'.used src} :: more
          let h ← linkAction cd hash eq {lists with now} s src
          return (← mkLambdaFVars #[i,ys,bs',us,s] (← checked [] h ws),← mkLambdaFVars #[i,ys,ws,bs',is,s] h)
        return mkAppN (mkConst ``Link.continued)
          #[words,inst,cd,s,n,partOf init 0,later end_ xs.length,turn,rest,B,R,us,partOf init 1,(← inferType here).appFn!.appArg!,here,hb,hr]
  -- What follows where the array `t.xs` is new. Its size and all of its words
  -- go by the names that the rules for lists have.
  let tableWords (t : Table) (bs s src : Expr) (go : Expr → Expr → MetaM Expr) : MetaM Expr := do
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
  let tabled (t : Table) (bs us s src : Expr) (apart := true) (origin := mkRawNatLit 0) (above below : List Listed := []) (tail : Option Expr := none) : MetaM Expr := do
    tableWords t bs s src fun ws src => do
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
      linkAction cd hash eq {lists with now} s src
  -- An array of the words `bs` and of so many elements.
  let array {α : Type} (bs size : Expr) (go : Table → MetaM α) : MetaM α :=
    withLocalDeclD `xs (mkApp (mkConst ``Array [0]) (mkConst ``U256)) fun xs => do
    withLocalDeclD `is (← mkEq bs (mkApp (mkConst ``wordsBytes) (mkApp (mkConst ``Link.cells) xs))) fun is => do
    withLocalDeclD `len (← mkEq (mkApp2 (mkConst ``Array.size [0]) (mkConst ``U256) xs) size) fun len => go ⟨xs,size,is,len⟩
  -- A loop that makes a table, or changes the one that is there.
  -- Check each table separately so later loops can refer to its result
  -- without retaining every reduction needed for its proof.
  let splitTable (h : Expr) : MetaM Expr := do
    hoist (← unused lists.part) (← inferType h) h
  -- Link two mutable tables in one turn, without flattening their addresses.
  let pairLoop (type n init turn rest : Expr) (breaks : Bool) : MetaM Expr := do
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
          let h ← tableWords high ts s src fun names src => do
            let head := {top with ws := names,bs := ts,us := u,table := some high,indexed := none,apart := apart || top.apart}
            let above := head :: others.take depth.length
            let below := others.drop (depth.length+1)
            let keep (r : Listed) := {r with apart := apart || r.apart}
            tabled low (mkApp u d) suffix s src (apart || lower.apart) ((lower.ends.map (·.2)).getD (mkRawNatLit 0))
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
    return ← splitTable <| mkAppN (mkConst ``Link.changedBoth)
      (#[type,inst,cd,s,n,partOf init 0,lo.xs,hi.xs,lo.size,hi.size,d,top.bs,top.us,turn,rest] ++ given)
  let tableLoop (type n init turn rest : Expr) (breaks : Bool) (there : Option Listed) (origin : Expr) : MetaM Expr := do
    let inst ← synthInstance (← mkAppM ``Carried #[type])
    let nat := mkConst ``Nat
    let list := toTypeExpr (List Nat)
    let own := mkConst ``Own
    let goes := mkConst ``Link.Grows
    let elems := mkApp (mkConst ``Array [0]) (mkConst ``U256)
    let state ← mkAppM ``Prod #[type,elems]
    let turned ← mkArrow state (← mkArrow own (mkConst ``Run))
    if (← opening rest).isSome then throwError "no rule for a place where paths meet after a loop that has a table. What follows an `if` has to be in both of its sides there: raise `join_after` in Tarn.toml"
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
            let h ← tabled t bs us s (turn.beta #[i,whole ys t.xs,next,out]) true origin [] (parents.map ({· with apart := true}))
            let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
            return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,next,out,k,o,t.is,t.len,same,hn,ho,s] h)
        let (R,hr) ← withLocalDeclD `s own fun s => do
          let h ← tabled t bs us s (rest.beta #[whole ys t.xs]) false origin [] parents
          let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
          return (← mkLambdaFVars #[i,ys,bs,us,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,t.is,t.len,same,s] h)
        return #[B,R,hb,hr]
      return ← splitTable <| mkAppN (mkConst ``Link.made_table) (#[type,inst,cd,s,n,partOf init 0,below,turn,rest] ++ given)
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
            let h ← tabled t (mkApp us d) lower s (turn.beta #[i,whole ys t.xs,next,out]) true origin
              (above.map ({· with apart := true})) (parent.map ({· with apart := true})) (some us)
            let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
            return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,same,under,t.is,t.len,next,out,k,o,hn,ho,s] h)
        let (R,hr) ← withLocalDeclD `s own fun s => do
          let h ← tabled t (mkApp us d) lower s (rest.beta #[whole ys t.xs]) l.apart origin above parent (some us)
          let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
          return (← mkLambdaFVars #[i,ys,bs,us,s] to,← mkLambdaFVars #[i,ys,t.xs,bs,us,same,under,t.is,t.len,s] h)
        return #[B,R,old.is,old.len,hb,hr]
      return ← splitTable <| mkAppN (mkConst ``Link.changedBelow) (#[type,inst,cd,s,n,partOf init 0,old.xs,old.size,d,top.bs,top.us,turn,rest] ++ given)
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
          let h ← tabled t bs us s (turn.beta #[i,whole ys t.xs,next,out]) true origin [] parents
          let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
          return (← mkLambdaFVars #[i,ys,bs,us,k,o,s] to,
            ← mkLambdaFVars #[i,ys,t.xs,bs,us,same,next,out,k,o,t.is,t.len,hn,ho,s] h)
      let (R,hr) ← withLocalDeclD `s own fun s => do
        let h ← tabled t bs us s (rest.beta #[whole ys t.xs]) l.apart origin [] parents
        let to ← withoutTable t.xs (unpaired (← inferType h).appArg!.headBeta)
        return (← mkLambdaFVars #[i,ys,bs,us,s] to,
          ← mkLambdaFVars #[i,ys,t.xs,bs,us,same,t.is,t.len,s] h)
      return #[B,R,old.is,old.len,hb,hr]
    return ← splitTable <| mkAppN (mkConst ``Link.changed) (#[type,inst,cd,s,n,partOf init 0,old.xs,l.bs,old.size,l.us,turn,rest] ++ given)
  if let .letE _ _ v body _ := e then return ← linkAction cd hash eq lists s (body.instantiate1 v) run
  if let some t := run then
    if let some (_,h) := t.joins.find? (·.1 == e.getAppFn) then return ← arrived h e.appArg! s t.run
  if e.isAppOf ``Link.leave then
    if (← tabled? (e.getArg! 0)).isSome then return ← tableTurn lists e s
    if (← listed? (e.getArg! 0)).isSome then return ← grownTurn lists.now e s
    if !lists.now.isEmpty then if let some h ← besideTurn? lists.now e s then return h
  -- The graph's run asks before each copy of a reply whether there are so many
  -- bytes. `to` are the bytes, and `h` the link without that.
  let within (to h : Expr) : MetaM Expr := (copiesIn to).foldrM (fun d h => mkAppM ``Link.within #[d,h]) h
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
    let #[type,n,init,turn,rest] := e.getAppArgs | throwError "expected a loop"
    let breaks := e.isAppOf ``Link.filled
    if let some words ← tabled? type then
      if pairOfTables type.appArg! then return ← pairLoop words n init turn rest breaks
      unless ← isEmptyTable (partOf init 1) do
        let l::_ := lists.now | throwError noTable
        return ← tableLoop words n init turn rest breaks (some l) ((l.ends.map (·.2)).getD (mkRawNatLit 0))
      let w::more ← lists.loops.get | throwError "the graph has no loop for this one"
      lists.loops.set more
      let origin ← match w.on with
        | none => pure (mkRawNatLit w.base)
        | some room => do
          let some (end_,_) := lists.now.head?.bind (·.ends) | throwError "a table lies on a list that ends nowhere"
          pure (offsetBy end_ room)
      let h ← tableLoop words n init turn rest breaks none origin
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
      unless mine do return ← openLoop type n init turn rest breaks (words.map (·.1))
    if let some (words,count) := words then
      let w::more ← lists.loops.get | throwError "the graph has no loop for this one"
      lists.loops.set more
      -- Only a single list can have the fixed header of a packed byte buffer.
      if count == 1 && !(partOf init 1).isAppOf ``List.nil then
        let h ← packedLoop words n init turn rest w
        let some t := run | return h
        let h ← hoist (← unused (t.part ++ `packed)) (← inferType h) h
        let same ← agreeRun lists.nodes t.part (← inferType h).appArg! t.run
        return ← hoist (← unused (t.part ++ `matches)) (← mkEq (mkApp2 e cd s) t.run) (← mkEqTrans h same)
      return ← if w.carries then heapedLoop words n init turn rest breaks w else grownLoop words n init turn rest breaks w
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
        let h ← linkAction cd hash eq lists s (turn.beta (#[i,make ys] ++ ways)) on
        return (← mkLambdaFVars #[i,ys,k,s] (← inferType h).appArg!,← mkLambdaFVars #[i,ys,k,s] h)
    let (R,hr) ← withLocalDeclD `i nat fun i => withLocalDeclD `ys list fun ys => withLocalDeclD `s own fun s => do
      let at_ := if quits then #[i] else #[]
      let on := looped.map fun (t,all) =>
        let count := if quits then i else (mkApp2 all[0]! all[4]! (mkApp (mkConst ``DAG.Head.count) all[6]!)).headBeta
        {t with run := goOn all all[8]! (mkApp4 (mkConst ``DAG.Head.env) all[6]! all[4]! count ys) s}
      let h ← linkAction cd hash eq lists s (rest.beta #[make ys]) on
      return (← mkLambdaFVars (at_ ++ #[ys,s]) (← inferType h).appArg!,← mkLambdaFVars (at_ ++ #[ys,s]) h)
    let h := mkAppN (mkConst (if quits then ``left_early else ``Link.turned)) #[type,inst,cd,s,n,init,turn,rest,B,R,hb,hr]
    let some t := whole | return h
    let some r ← stepRun t.run | return h
    let is := mkAppN (mkConst ``past_loop) r.all
    let some (_,_,to) := (← inferType is).eq? | throwError "expected an equation"
    let is := r.same.elim is fun same => eqTrans t.run r.run to same is
    return eqTrans (mkApp2 e cd s) to t.run h (mkAppN (mkConst ``Eq.symm [1]) #[mkConst ``Run,t.run,to,is])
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
        let h ← rest s src (at? after next)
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
        rest s src (at? (runs.map fun (no,yes) => if test.appArg!.isBVar then yes else no)
          (if door.isSome then 0 else next)) door
      else linkAction cd hash eq after s src run
    let h := mkApp2 rule (← inferType pr).appArg! pr
    if test.isAppOfArity ``_root_.ite 5 then parted h else return h
  let changeWith (rule : Expr) (to : Option Expr := none) : MetaM Expr := do
    let alone : MetaM Expr := do
      let h ← continueWith rule
      match to with
      | some to => within to h
      | none => return h
    let some t := run | alone
    let some {step := c, all, go, ..} ← stepRun t.run | alone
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
      mkLambdaFVars #[s] (← rest s next (some {t with run := go p all[3]! e2 s, count := 0}))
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
      let yes ← rest s (e.getArg! 3) (at? (runs.map (·.2)) next) none on
      let no ← if reverts then mkEqRefl (mkApp2 b cd s) else rest s b (at? (runs.map (·.1)) next) none off
      return ← parted <| mkAppN (mkConst ``Link.split_on) #[cd,s,t,p,e.getArg! 2,is,e.getArg! 3,b,
        (← inferType yes).appArg!,(← inferType no).appArg!,yes,no]
    let args := #[cd, s, p.appFn!.appArg!, p.appArg!, e.getArg! 3]
    let door := run.bind (·.door? p)
    if reverts then return ← continueWith (mkAppN (mkConst ``Link.elseFail) args) door
    let runs ← tested
    let (on,off) := lists.arms (e.getArg! 3) b
    let yes ← rest s (e.getArg! 3) (at? (runs.map (·.2)) 0) door on
    let no ← linkAction cd hash eq off s b (at? (runs.map (·.1)) 0)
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
      let h ← rest s (k.beta #[bs]) (at? (runs.map (·.2)) next)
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
      let h ← tabled t bs us s (k.beta #[t.xs]) apart ((ends.map (·.2)).getD (mkRawNatLit 0)) above below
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
      let h ← if a.isAppOf ``Link.probe then rest s (k.beta #[arg]) (on.map ({· with count := 0}))
        else linkAction cd hash eq lists s (k.beta #[arg]) on
      return (← mkLambdaFVars #[d,x] (← inferType h).appArg!,← mkLambdaFVars #[d,x] h)
    let law := if a.isAppOf ``Link.probe then ``Link.probed else if a.isAppOf ``Tx.recover then ``Link.recovered
      else if a.isAppOf ``Tx.precompileSliceReply then ``Link.fullSlice
      else if a.isAppOf ``Tx.precompileReply then ``Link.fullCall
      else if a.isAppOf ``Tx.precompileSlice then ``Link.slicedCall
      else ``Link.precompiled
    return mkAppN (mkConst law) (#[cd,s] ++ a.getAppArgs ++ #[k,R,hk])
  let under (x : Name) (type : Expr) (on : Expr → Option Track) : MetaM (Expr × Expr) := withLocalDeclD x type fun x => do
    let h ← linkAction cd hash eq lists s (k.beta #[x]) (on x)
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
  let h ← linkAction cd hash eq lists s (if a.isAppOfArity ``Link.named 1 then next.replace value? else next) run
  return mkAppN (mkConst ``Link.passed) #[e.getArg! 2,cd,s,a,read.appFn!.appArg!,k,← mkEqRefl read,(← inferType h).appArg!,h]

private theorem flag_word (n : Nat) : boolWord (decide (n = 1)) = weq n 1 := by
  by_cases h : n = 1 <;> simp [boolWord, weq, h]

private theorem flag_nat (n : Nat) : (decide (n = 1)).toNat = weq n 1 := by
  by_cases h : n = 1 <;> simp [weq, h]

private theorem not_flag (n : Nat) :
    (!decide (n = 1)) = decide (weq n 1 = 0) := by
  by_cases h : n = 1 <;> simp [weq, h]

private theorem throw_bind {α β : Type} (e : List Nat) (k : α → Tx β) : ((throw e : Tx α) >>= k) = throw e := rfl
private theorem view_throw {α : Type} (e : List Nat) : (throw e : View α).toTx = throw e := rfl
private theorem zero_word : (0 : U256).val = 0 := rfl
private theorem zero_addr : (0 : Address).val = 0 := rfl
/-- What a constant field of zero leaves of the test that it fits. -/
private theorem zero_fits {β : Type} (n : Nat) (d : List Nat) (k : Unit → Tx β) :
    (Core.req (decide (0 ≤ n)) d >>= k) = k () := by
  rw [decide_eq_true (Nat.zero_le n)]
  simp [Core.req]
/-- `CallBytes` of no bytes, `⟨0,0⟩`: no test of the length and no copy. -/
private theorem no_bytes {β : Type} (off : Nat) (k : List Nat → Tx β) : (Link.copied off 0 >>= k) = k [] := by
  have none (d) : bytesAt d off 0 = [] := by simp [bytesAt]
  rw [Link.copied,decide_eq_true (by decide : 0 < 2^64)]; funext cd s; simp only [none,Core.req]; rfl
private theorem no_tail : Arg.ofBytes [] = .tail (wordsBytes [0]) := rfl

private theorem addr_word (n : Nat) : (Address.ofWord n).val = wand n (2^160-1) := rfl
private theorem small_word (x : Nat) : (Fp.ofWord x : Fp 256).val = wmod x 256 := rfl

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
private theorem masked (n : Nat) : wand n (2^256-1) < 2^256 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
/-- What `Word256.ofNat` keeps, as a number with its bound, which every place
    for a word takes. -/
private theorem hash_word {d : Domain} (n : Nat) : (Word256.ofNat n : Word256 d) = ⟨wand n (2^256-1),masked n⟩ :=
  (Word256.eqVal _ _).mpr (Tarn.and_low 256 n).symm
private theorem field_word (s m : Nat) (w : U256) : (U256.field s m w).val = wand (wshr s w.val) m := rfl
private theorem of_word (s m w : Nat) : fieldOf s m w = wand (wshr s w) m := rfl
private theorem with_word (s k w v : Nat) : withField s k w v = wor (wand w k) (wshl s v) := rfl

private theorem shr_small (s x : Nat) (h : x < W) : wshr s x < W := by
  unfold wshr
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) h
  · decide

private theorem byte_small (s x : Nat) : wbyte s x < W := by
  unfold wbyte
  split
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  · decide

/-- Keep a decision intact through simplification, until it can be grouped
    with other results of the same test. -/
private def decision (c x y : Nat) := Tarn.choose c x y

/-- A table stays live across word selections. Keep the two operands in
    the same region without introducing a control-flow join. -/
private theorem maskDecision (c x y : Nat) (hx : x < W) (hy : y < W) :
    decision c x y = wxor x (wmul (wiszero c) (wxor x y)) := by
  have lt : x ^^^ y < W := Nat.xor_lt_two_pow hx hy
  by_cases eq : c = 0
  · simp only [decision,Tarn.choose,eq,wxor,wmul,wiszero,ite_true,Nat.one_mul]
    change y = x ^^^ ((x ^^^ y) % W)
    rw [Nat.mod_eq_of_lt lt,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · simp [decision,Tarn.choose,eq,wxor,wmul,wiszero]

private theorem chooseBound (c x y : Nat) (hx : x < W) (hy : y < W) : decision c x y < W := by
  unfold decision Tarn.choose
  split <;> assumption

private theorem andBound (x y : Nat) (hy : y < W) : wand x y < W := Nat.lt_of_le_of_lt Nat.and_le_right hy
private theorem orBound (x y : Nat) (hx : x < W) (hy : y < W) : wor x y < W := Nat.or_lt_two_pow hx hy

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

/-- Only the smaller operand has to fit when the comparison selects it.
    Calldata lengths are plain naturals until the ABI checks run. -/
private theorem min_right (x y : Nat) (hy : y < W) :
    min x y = wxor y (wmul (wlt x y) (wxor x y)) := by
  by_cases h : x < y
  · have small : x ^^^ y < W := Nat.xor_lt_two_pow (Nat.lt_trans h hy) hy
    rw [Nat.min_eq_left (Nat.le_of_lt h)]
    show x = y ^^^ ((if x < y then 1 else 0) * (x ^^^ y)) % W
    rw [ite_eq_left h,Nat.one_mul,Nat.mod_eq_of_lt small,Nat.xor_comm x,← Nat.xor_assoc,
      Nat.xor_self,Nat.zero_xor]
  · simp [Nat.min_eq_right (Nat.le_of_not_lt h),wxor,wmul,wlt,h]

private theorem min_left (x y : Nat) (hx : x < W) :
    min x y = wxor x (wmul (wlt y x) (wxor y x)) :=
  (Nat.min_comm x y).trans (min_right y x hx)

/-- Keep the calldata word bound when a selection uses a raw read. -/
private theorem boundedRead (α : Type) (off : Nat) (k : Nat → Tx α) :
    (Core.callWord off >>= k) = (argument off >>= fun x => k x.val) := by
  unfold Core.callWord
  rfl

private theorem chooseZero (c x y : Nat) :
    Tarn.choose c x y = if c = 0 then y else x := rfl

private theorem chooseIf (p : Prop) [Decidable p] (x y : Nat) :
    (if p then x else y) = decision (boolWord (decide p)) x y := by
  by_cases h : p <;> simp [h,decision,Tarn.choose,boolWord]

private def chosen (e : Expr) : MetaM (Option Simp.Result) := do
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
  let proof ← if easy (e.getArg! 3) && easy e.appArg! then do
      let some hm ← bounded? (e.getArg! 3) | return none
      let some hn ← bounded? e.appArg! | return none
      pure (mkAppN (mkConst ``Link.nat_ite) #[e.getArg! 1,e.getArg! 2,e.getArg! 3,e.getArg! 4,hm,hn])
    else pure (mkAppN (mkConst ``chooseIf) #[e.getArg! 1,e.getArg! 2,e.getArg! 3,e.getArg! 4])
  let some (_,_,to) := (← inferType proof).eq? | return none
  return some {expr := to,proof? := some proof}

/- A flag of a condition with each `if p then a else b` in it as a test of a
    word, and why. None where it has none. A flag that is stored or returned
    is a word already, by `Link.flag_ite`. -/
private theorem chooseBool (p : Prop) [Decidable p] (a b : Bool) :
    (if p then a else b) = decide (decision (boolWord (decide p)) (boolWord a) (boolWord b) ≠ 0) := by
  by_cases h : p <;> cases a <;> cases b <;> simp [h,boolWord,decision,Tarn.choose]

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

private theorem retest {α : Type} {p : Prop} (i j : Decidable p) (a b : α) :
    @_root_.ite α p i a b = @_root_.ite α p j a b := by
  cases i <;> cases j <;> first | rfl | contradiction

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

/-- A square fits exactly when the high half of the operand is zero. -/
private theorem square (x : U256) :
    (Surface.Checked.mul x x : Tx U256) = Link.named (Link.product x x) >>= fun y =>
      if wshr 128 x.val = 0 then pure y else Link.abort 0x4e487b71 [0x11] := by
  show _ = if wshr 128 x.val = 0 then pure (Link.product x x) else _
  rw [Surface.Checked.mul_eq,wshr,ite_eq_left (show 128 < 256 by decide)]
  have width : 2^128 * 2^128 = 2^256 := by decide
  by_cases small : x.val < 2^128
  · have fits : x.val * x.val < 2^256 := by
      rw [← width]
      exact Nat.mul_lt_mul_of_lt_of_lt small small
    rw [dite_eq_left fits,Nat.div_eq_of_lt small,ite_eq_left rfl]
    congr 2
    exact (Nat.mod_eq_of_lt fits).symm
  · have le := Nat.le_of_not_gt small
    have wrap := Nat.mul_le_mul le le
    rw [width] at wrap
    have nz : x.val / 2^128 ≠ 0 := fun h => small ((Nat.div_eq_zero_iff.mp h).resolve_left (by decide))
    rw [dite_eq_right (Nat.not_lt.mpr wrap),ite_eq_right nz,Link.panic_eq]

private theorem sumGuard (a b : U256) (k : U256 → Link.Entry) :
    (Surface.Checked.add a b >>= k) =
      if ¬wadd a.val b.val < a.val then k ⟨wadd a.val b.val,Link.add_lt _ _⟩
      else Link.abort 0x4e487b71 [0x11] := by
  change ((if wadd a.val b.val < a.val then throw (Surface.panicPayload 0x11) else
    pure (Surface.Checked.Operand.pack (wadd a.val b.val))) >>= k) = _
  rw [Link.packAdd,← Link.panic_eq]
  by_cases h : wadd a.val b.val < a.val <;> simp only [h, ite_true, ite_false, not_false_eq_true, not_true_eq_false] <;> rfl

private theorem diffGuard (a b : U256) (k : U256 → Link.Entry) :
    (Surface.Checked.sub a b >>= k) =
      if ¬a.val < b.val then k ⟨wsub a.val b.val,Link.sub_lt _ _⟩
      else Link.abort 0x4e487b71 [0x11] := by
  change ((if a.val < b.val then throw (Surface.panicPayload 0x11) else
    pure (Surface.Checked.Operand.pack (wsub a.val b.val))) >>= k) = _
  rw [Link.packSub,← Link.panic_eq]
  by_cases h : a.val < b.val <;> simp only [h, ite_true, ite_false, not_false_eq_true, not_true_eq_false] <;> rfl

private theorem sameFailure (p q : Prop) [Decidable p] [Decidable q] (go : Link.Entry) (sel : Nat) (xs : List Nat) :
    (if p then (if q then go else Link.abort sel xs) else Link.abort sel xs) =
      (if p ∧ q then go else Link.abort sel xs) := by
  by_cases hp : p <;> simp [hp]

private theorem useNamed (x : U256) (k : U256 → Link.Entry) : (Link.named x >>= k) = k x := rfl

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

private theorem choice_small (p : Prop) [Decidable p] (x y : Nat)
    (a : x < W) (b : y < W) : (if p then x else y) < W := by split <;> assumption

private partial def carryBound (x : Expr) : MetaM (Option Expr) := do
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

private def tableWord (v : Expr) : MetaM (Option Expr) := do
  let some h ← carryBound v | return none
  return some (mkApp3 (mkConst ``Word256.mk) (mkConst ``Domain.uint) v h)

open Tarn.Surface.StdDo in
private theorem readNats (xs : Array Nat) (i : Nat) :
    (liftM (xs[i] : May Nat) : Tx Nat) =
      Core.req (decide (i < xs.size)) (Surface.panicPayload 0x32) >>= fun _ =>
        pure (Surface.StdDo.uncheckedRead xs i) := by
  simp only [getElem,Core.req,uncheckedRead]
  by_cases h : i < xs.size
  · simp only [h,dite_eq_left,decide_true,getElem!_pos]; rfl
  · simp only [h,decide_false]; rfl

private theorem writeNats (xs : Array Nat) (i v : Nat) :
    (liftM (Surface.MemArray.set xs i v) : Tx (Array Nat)) =
      Core.req (decide (i < xs.size)) (Surface.panicPayload 0x32) >>= fun _ =>
        pure (xs.set! i v) := by
  unfold Surface.MemArray.set Surface.Checked.set Core.req
  split <;> simp only [*,decide_true,decide_false] <;> rfl

private theorem natSize (xs : Array U256) : (Link.asNats xs).size = xs.size :=
  Array.size_map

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

private theorem underMask (x y : Nat) (f : Nat → Nat) (z : Nat)
    (zero : f 0 = z) (one : f 1 = z) : f (weq x y) = z := by
  unfold weq
  split <;> assumption

private theorem mulZero (x : Nat) : wmul 0 x = 0 := by simp [wmul]
private theorem xorZero (x : Nat) : wxor x 0 = x := Nat.xor_zero _
private theorem zeroXor (x : Nat) : wxor 0 x = x := Nat.zero_xor _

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
  if f.hasFVar || f.hasMVar then return none
  let a := f.beta #[mkNatLit 0]
  let b := f.beta #[mkNatLit 1]
  let some x := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} a)).rawNatLit? | return none
  let some y := (← ofExceptKernelException (Lean.Kernel.whnf (← getEnv) {} b)).rawNatLit? | return none
  if x != y then return none
  let w := mkNatLit x
  let r := mkAppN (mkConst ``underMask) (cond.getAppArgs ++ #[f,w,← mkEqRefl w,← mkEqRefl w])
  return some {expr := w, proof? := some r}

private theorem chooseWord (c x y : Nat) (hx : x < W) (hy : y < W) :
    (⟨decision c x y,chooseBound c x y hx hy⟩ : U256) =
      if c = 0 then ⟨y,hy⟩ else ⟨x,hx⟩ := by
  unfold decision Tarn.choose
  split <;> rfl

private theorem chooseMore {σ : Type} {c : Nat} {w a b : U256} {ws xs ys : σ}
    (h : w = if c = 0 then a else b) (hs : ws = if c = 0 then xs else ys) :
    (w,ws) = if c = 0 then (a,xs) else (b,ys) := by
  rw [h,hs]
  split <;> rfl

private theorem chooseTogether {σ : Type} {c : Nat} {w a b : σ}
    (h : w = if c = 0 then a else b) (k : σ → Link.Entry) :
    k w = Link.joined k (fun j => if c = 0 then j a else j b) := by
  rw [h]
  unfold Link.joined
  split <;> rfl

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
  if !c.hasFVar && !c.hasMVar then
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

/-! ### Words that a `let` names

simp writes the value of a `let` out at each use, and a chain of them doubles
what is written at each step. So `let x := v; b` becomes `kept v >>= fun x => b`
before it comes to that. Once `b` is simplified, with the helpers in it opened,
`kept` is `Link.named` if `b` has `x` twice, and is filled in if not. So each
operation of the source is written once, and what is read grows with its
length. A name is no node of the graph and costs no gas. It puts what it names
in front of what follows, and the optimizer takes the words of a frame where
they are first read (`FGraph::first_use` in `src/graph.rs`).

An `Address` and a `Bool` are written out as before. As words that are bound,
one would be masked again and the other compared with 0. -/

/-- A word that a `let` of the source names, in any kind of action. -/
private def kept {m : Type → Type} [Monad m] (x : U256) : m U256 := pure x

private theorem kept_view (x : U256) : (kept x : View U256).toTx = kept x := rfl
private theorem kept_query (x : U256) : (kept x : Query U256).toTx = kept x := rfl
private theorem kept_may (x : U256) : (liftM (kept x : May U256) : Tx U256) = kept x := rfl
private theorem kept_pure (x : U256) : (liftM (kept x : Surface.Pure U256) : View U256) = kept x := rfl

-- Without these the kernel would unfold all that follows to compare it.
private theorem kept_tx {β : Type} (x : U256) (k : U256 → Tx β) : k x = (kept x >>= k) := rfl
private theorem kept_in_view {β : Type} (x : U256) (k : U256 → View β) : k x = (kept x >>= k) := rfl
private theorem kept_in_query {β : Type} (x : U256) (k : U256 → Query β) : k x = (kept x >>= k) := rfl
private theorem kept_in_may {β : Type} (x : U256) (k : U256 → May β) : k x = (kept x >>= k) := rfl
private theorem kept_in_pure {β : Type} (x : U256) (k : U256 → Surface.Pure β) : k x = (kept x >>= k) := rfl
private theorem kept_named {β : Type} {x y : U256} (is : x = y) (k : U256 → Tx β) : (kept x >>= k) = Link.named y >>= k := by
  subst is; rfl
private theorem pure_named {α β : Type} {v : α} {x : U256} (get : U256 → α) (same : get x = v) (k : α → Tx β) :
    (pure v >>= k) = Link.named x >>= fun w => k (get w) := by subst same; rfl

private theorem same_bound {x : U256} {n : Nat} (is : x.val = n) : n < 2^256 := is ▸ x.bound
private theorem same_uint {x : U256} {n : Nat} (is : x.val = n) : x = ⟨n,same_bound is⟩ := by subst is; rfl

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

/-- A large source can outlive one elaborator process. Each checkpoint
    stores only the name of a checked equation from the original entry.
    Importing its RHS avoids replaying the preceding simplifier passes. -/
initialize sourceStages : SimplePersistentEnvExtension (Name × Name) (Array (Name × Name)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

private def sourceStage (env : Environment) (name : Name) : Option Name :=
  let stages := sourceStages.getState env
  [`cells,`accesses,`words,`scalars].find? fun pass => stages.contains (name,pass)

private def checkpoint (name pass : Name) := name ++ `checkpoint ++ pass

private def largeSource (e : Expr) : MetaM Bool := do
  if (← (ShareCommon.shareCommon' e).numObjs) ≥ 65536 then return true
  let count ← IO.mkRef 0
  e.forEach fun t => do
    if t.isAppOfArity ``Link.loop 5 || t.isAppOfArity ``Link.filled 5 then count.modify (·+1)
  return (← count.get) ≥ 32

/-- Normalize typed actions before reification. External tables supply the
    decoder equations in addition to the common source rules. The table is
    normalized with its `handlers` closed. A rule in `first` goes before one
    of `rulesABI` that also applies. Each is opened on its own where
    the table runs it, and `<name>.<handler>.same` is the proof. -/
def specializeTx (name : Name) (decls rulesABI : Array Name) (methods : Array (Name × Syntax) := #[])
    (first : Array Name := #[]) : CommandElabM Unit := do
  let .defnInfo info ← getConstInfo name | throwError "expected a definition"
  let most ← joinAfter
  let resume := sourceStage (← getEnv) name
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
    for n in rulesABI ++ viewRules ++ #[``not_flag,``throw_bind,``view_throw,``kept_view,``kept_query,``kept_may,``kept_pure,``zero_word,``zero_addr,``zero_fits,``no_bytes,``no_tail,``flag_word,``flag_nat,``addr_word,``small_word,``hash_word,``field_word,``of_word,``with_word,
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
    let base := Simp.mkDefaultMethodsCore #[]
    let effort ← IO.mkRef ({} : Effort)
    let post (e : Expr) : Simp.SimpM Simp.Step := do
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
      if let some r ← chosen e then return .visit r
      if let some r ← flagTests e then return .visit r
      if let some r ← picked e then return .visit r
      if let some r ← leaves e (rulesABI.contains ``FromPure.start) then return .visit r
      if !lifted then
        if let some r ← narrowLoop e then return .visit r
      if let some r ← recoded e then return .visit r
      if let some (t,h) ← retested e then return .visit {expr := t,proof? := some h}
      base.post e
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
      -- Check large closed transformations as separate declarations.
      -- The kernel can release its cache for each pass before checking
      -- the next, and later passes refer to the proofs by name.
      let stage (label : Name) (lhs : Expr) (result : Simp.Result) : MetaM Simp.Result := do
        unless lifted && result.proof?.isSome do return result
        Meta.resetCache
        let thm ← unused (name ++ `specialized ++ label)
        withCurrHeartbeats <| Read.checkEquation thm (ShareCommon.shareCommon lhs) (ShareCommon.shareCommon result.expr) (← result.getProof)
        return {expr := result.expr, proof? := some (mkConst thm)}
      let save (pass : Name) (r : Simp.Result) : MetaM Simp.Result := do
        let thm := checkpoint name pass
        Meta.resetCache
        withCurrHeartbeats <| Read.checkEquation thm (mkConst name) (ShareCommon.shareCommon r.expr) (← r.getProof)
        modifyEnv fun env => sourceStages.addEntry env (name,pass)
        paused.set true
        return {expr := r.expr,proof? := some (mkConst thm)}
      let r ← if let some pass := resume then do
          let thm := checkpoint name pass
          let some (_,_,rhs) := (← getConstInfo thm).type.eq? | throwError "expected a source equation"
          pure ({expr := rhs, proof? := some (mkConst thm)} : Simp.Result)
        else do
          met.set false
          early.set false
          effort.set {}
          let (r,_) ← Simp.main e ctx (methods := {base with pre := named true, post := joining})
          let (some_,early) := (← met.get,← early.get)
          let r ← if some_ && (r.expr.find? (·.isAppOf ``Array.replicate)).isNone && Joining.copied r.expr > most || !some_ && !early then pure r else
            effort.set {again := true}
            pure (← Simp.main e ctx (methods := {base with pre := named false, post})).1
          let r ← stage `control e r
          if delayed.isEmpty then pure r else do
            let (t,_) ← Simp.main r.expr scalarCtx (methods := {base with post})
            r.mkEqTrans (← stage `scalar r.expr t)
      if resume == some `cells then return r
      if lifted && resume.isNone && (← largeSource r.expr) then
        return ← save `scalars r
      let arrays := lifted && (r.expr.find? fun x => x.isAppOf ``Array.replicate ||
          x.isAppOf ``Link.loop || x.isAppOf ``Link.filled).isSome
      let check (pass : Name) (p : Expr) : MetaM Expr := do
        unless lifted do return p
        let n ← unused (name ++ `specialized ++ pass)
        withCurrHeartbeats <| hoist n (← inferType p) p
      let r ← if !arrays || resume == some `words || resume == some `accesses then pure r else do
        r.mkEqTrans (← stage `words r.expr (← FromPure.wordLoops r.expr (check `loop)))
      if resume == some `scalars then return ← save `words r
      let r ← if !arrays || resume == some `accesses then pure r else do
        let memory ← stage `memory r.expr (← FromPure.memory r.expr (check `access))
        let passes ← stage `passes memory.expr (← FromPure.expandPasses memory.expr)
        r.mkEqTrans (← memory.mkEqTrans passes)
      if resume == some `words then return ← save `accesses r
      -- Allocate before the first use, including the bounds check that
      -- precedes a read or write. Subsequent uses share the same table.
      let r ← if !(r.expr.find? (·.isAppOf ``Array.replicate)).isSome then pure r else do
        let pre (e : Expr) : Simp.SimpM Simp.Step := do
          if !lifted then
            if let some r ← cellAction e then return .visit r
          -- A pass that allocates repeated cells has nothing to do in
          -- scalar expressions or turns without an initializer. Skipping
          -- them also preserves the sharing proved by the memory pass.
          if lifted && (e.find? (·.isAppOf ``Array.replicate)).isNone then return .done {expr := e}
          if let some r ← replicated e then return .visit r
          return .continue
        if lifted then
          let (t,_) ← withCurrHeartbeats <| Simp.main r.expr (← Simp.mkContext config) (methods := {base with pre})
          return ← r.mkEqTrans (← stage `cells r.expr t)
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
      if resume == some `accesses then return ← save `cells r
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
  if ← paused.get then
    if resume.isNone then logInfo m!"Tx staged source {name}"
    return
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
          if let some x ← reduceProj? u then return .done x
      return .done e)
    if (value.find? (·.isAppOf ``Link.poke)).isSome then
      let mask (e : Expr) : Simp.SimpM Simp.Step := do
        unless e.isAppOfArity ``decision 3 do return .continue
        let x := e.getArg! 1
        let y := e.appArg!
        let some hx ← carryBound x | throwError "cannot mask an unbounded choice {x.getAppFn}"
        let some hy ← carryBound y | throwError "cannot mask an unbounded choice {y.getAppFn}"
        let h := mkApp5 (mkConst ``maskDecision) (e.getArg! 0) x y hx hy
        return .done {expr := (← inferType h).appArg!, proof? := some h}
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

/-- How many nodes of a graph one declaration looks up in its trie. -/
private def lookups := 1024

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

/-- For a large staged source the list of nodes is kernel data. Compiling
    every cons into executable code in the same module as the source
    retains all of those compiler artifacts. The cache supplies proposals
    only. The graph proof and the source link refer to the declaration. -/
initialize proposals : SimplePersistentEnvExtension (Name × DAG.Entry) (Array (Name × DAG.Entry)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def entryValue (read : Name) : MetaM DAG.Entry := do
  if let some (_,a) := (proposals.getState (← getEnv)).find? (·.1 == read) then return a
  unsafe evalExpr DAG.Entry (mkConst ``DAG.Entry) (mkConst read)

/-- Define `name` as the entry of the arms `ap`. More than `lookups` nodes are
    definitions of their own, each with the next behind it: Lean's compiler goes
    about six calls deeper for every element of a list that is written out. For
    the body it goes deeper with every part, and less than one call for each. -/
def addRead (name ap : Name) : MetaM Nat := do
  let entry ← match DAG.lowerMany (← unsafe evalExpr DAG.Arms (mkConst ``DAG.Arms) (mkConst ap)) with
    | .ok (entry,_) => pure entry
    | .error msg => throwError msg
  let staged := (sourceStage (← getEnv) name.getPrefix).isSome && entry.nodes.length > 8 * lookups
  if staged then modifyEnv fun env => proposals.addEntry env (name,entry)
  let add (name : Name) (type value : Expr) : MetaM Unit := do
    let value := ShareCommon.shareCommon' value
    let hints := .regular (getMaxHeight (← getEnv) value + 1)
    let decl := Declaration.defnDecl {name, levelParams := [], type, value, hints, safety := .safe}
    withAtLeastMaxRecDepth (← value.numObjs) do
      if staged then
        addDecl decl
        modifyEnv (addNoncomputable · name)
      else addAndCompile decl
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

-- Expose a child region without running through its writes. The final
-- link still compares the result with Grow.run in the kernel.
open DAG in
private def child (v : Kernel.Env → Nat → Nat) (cd : TxCall) (ex : Extra)
    (wide : Option Wide) (b : Grow) (f : Front) (out : Out) (p : Grow) (o k : Tail) : Tail :=
  fun e => b.run v cd ex (fun _ _ => .halts)
    (out.eval v cd ex (fun e => f.lead.bytes (v e) ++ contents e) fun d e2 =>
      p.run v cd {ex with ret := d} o k
        (refill e2 (if wide.isNone && f.across then e.arr else unders e2)))
    (refill e (if wide.isNone && f.across then e.arr else topped [] e.arr))

private def appendPiece (e : Kernel.Env) (bs : List Nat) : Kernel.Env :=
  DAG.lay e (DAG.contents e ++ bs)

/-- Cut a wide turn at the carried words and individual table writes.
    The two sides use different environment projections. Reducing an
    entire turn by reflexivity keeps all preceding writes and arithmetic
    reductions alive for every word. Split again at an arithmetic
    operator if a single word still has a large expression. -/
private partial def compareFrame (fresh : MetaM Name) (memo : IO.Ref (Std.HashMap (Expr × Expr) Expr))
    (lhs rhs : Expr) (depth := 0) : MetaM Expr := do
  if lhs == rhs then return ← mkEqRefl lhs
  if let some proof := (← memo.get)[(lhs,rhs)]? then return proof
  let save (proof : Expr) := do
    -- Keep a few arithmetic steps in one proof. Each checked boundary
    -- releases the kernel's reduction cache. The type annotation keeps
    -- congruence from rechecking the leaves against the entire turn.
    let expected ← mkEq lhs rhs
    let h ← if depth % 4 == 0 then hoist (← fresh) expected proof
      else pure (mkExpectedPropHint proof expected)
    memo.modify (·.insert (lhs,rhs) h)
    return h
  let type ← inferType lhs
  let list := toTypeExpr (List Nat)
  let width ← lhs.numObjs
  let other ← rhs.numObjs
  -- Large shared terms need only the outer operators separated. Small
  -- words with costly environment projections benefit from finer cuts.
  let scalar := type.isConstOf ``Nat && ((width > 1024 && depth < 8) ||
    (width > 96 && width ≤ 1024 && other > 4096 && depth < 80))
  -- Stop arithmetic reduction at the operator. A carried word can
  -- itself be a large expression over several table projections.
  let ops := [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod, ``Nat.div, ``Nat.land, ``Nat.lor, ``Nat.xor]
  let (a,b) ← if type == list || scalar then do
      let expose (t : Expr) := withCanUnfoldPred (fun _ c =>
        pure (!([ ``DAG.splice, ``Tarn.bytesOf, ``Tarn.bytesAt, ``DAG.cellOf, ``_root_.ite ] ++ ops).contains c.name)) (whnf t)
      pure (← expose lhs, ← expose rhs)
    else pure (lhs,rhs)
  let branch := scalar && a.isAppOfArity ``_root_.ite 5
  let f := a.getAppFn
  unless f == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs &&
      (f.isFVar || f.isConstOf ``DAG.splice || f.isConstOf ``List.cons ||
       f.isConstOf ``Tarn.bytesOf || f.isConstOf ``DAG.cellOf || branch || (scalar && f.constName?.any ops.contains)) && a.isApp do
    return ← save (← mkEqRefl lhs)
  let skip := if branch then 3 else if f.isConstOf ``List.cons then 1 else 0
  let xs := a.getAppArgs
  let ys := b.getAppArgs
  let mut proof ← mkEqRefl (mkAppN f xs[:skip])
  for i in [skip:xs.size] do
    proof ← mkCongr proof (← compareFrame fresh memo xs[i]! ys[i]! (if scalar then depth+1 else depth))
  save proof

/-- Paths through the two operands of each iterator or branch identify
    the equations independently of which ones an earlier module finished.
    Reopen the telescope against this visit's variables. The parent proof
    is still checked with the actual arguments and conclusion. -/
private structure TurnSlice where
  base : Name
  used : IO.Ref Nat
  limit : Nat

private def TurnSlice.reuse (name : Name) (lhs rhs : Expr) : MetaM Expr := do
  let c ← Closure.mkValueTypeClosure (← mkEq lhs rhs) (← mkEqRefl lhs) (zetaDelta := false)
  unless c.type == (← getConstInfo name).type do
    throwError "the imported turn {name} does not match this entry"
  return mkAppN (mkConst name c.levelArgs.toList) c.exprArgs

-- Equality of the test suffices regardless of how it was decided.
private theorem sameTest (α : Type) (p q : Prop) (d : Decidable p) (e : Decidable q)
    (h : p = q) : @_root_.ite α p d = @_root_.ite α q e := by
  subst q
  rw [Subsingleton.elim d e]

/-- Compare the two runs down to one turn at a time. Reducing a concrete
    trip count while looking for a common head can execute the entire
    prefix of a table computation. Keep each iterator abstract until both
    sides agree on the turn and the continuation. -/
private partial def compareTurns (slice : TurnSlice) (path : Nat) (lhs rhs : Expr) : MetaM Expr := do
  let name := slice.base.appendIndexAfter path
  if (← getEnv).contains name then return ← TurnSlice.reuse name lhs rhs
  let index ← IO.mkRef 0
  let fresh : MetaM Name := do
    let i := (← index.get) + 1
    index.set i
    return (name ++ `frame).appendIndexAfter i
  -- Keep the preceding environment shared across consecutive writes.
  -- Reducing the recursor with the entire environment and continuations
  -- in scope can copy all the earlier splices at each step.
  let rec view (t : Expr) : MetaM Expr := do
    let t ← withCanUnfoldPred (fun _ c =>
      pure (![ ``DAG.iterate, ``DAG.grow, ``_root_.ite, ``DAG.Grow.run, ``DAG.Flow.eval ].contains c.name)) (whnf t)
    -- Reduce a control step with a fresh environment first. A hash of
    -- many reads otherwise duplicates the entire preceding memory state.
    if t.isAppOfArity ``DAG.Flow.eval 7 then
      let #[v,cd,ex,p,k,e,s] := t.getAppArgs | return t
      -- An early exit applies the continuation to an updated frame.
      -- Stop again at Flow.eval before unfolding that continuation:
      -- its first step may already be the next loop.
      if p.isAppOfArity ``DAG.Flow.next 2 then
        let nat := mkConst ``Nat
        let values := mkApp4 (mkConst ``List.map [0,0]) nat nat (mkApp v e).headBeta p.appArg!
        let frame := mkApp3 (mkConst ``DAG.assign) e p.appFn!.appArg! values
        return ← view (mkApp2 k frame s)
      return ← withLocalDeclD `env (mkConst ``Kernel.Env) fun z => do
        let u ← withCanUnfoldPred (fun _ c =>
          pure (![ ``DAG.iterate, ``DAG.grow, ``_root_.ite, ``DAG.Grow.run ].contains c.name))
          (whnf (mkAppN (mkConst ``DAG.Flow.eval) #[v,cd,ex,p,k,z,s]))
        let u ← if u.isAppOf ``DAG.Grow.run then view u else pure u
        return u.replaceFVar z e
    unless t.isAppOfArity ``DAG.Grow.run 8 do return t
    let #[v,cd,ex,p,out,k,e,s] := t.getAppArgs | return t
    let go (p e : Expr) := mkAppN (mkConst ``DAG.Grow.run) #[v,cd,ex,p,out,k,e,s]
    let word (x : Expr) := (mkApp2 v e x).headBeta
    let arr := mkApp (mkConst ``Kernel.Env.arr) e
    let xs := p.getAppArgs
    match p.getAppFn.constName? with
    | some ``DAG.Grow.built =>
      let entry := mkAppN (mkConst ``child) #[v,cd,ex,xs[2]!,xs[3]!,xs[4]!,xs[5]!,xs[6]!,out,k,e,s]
      let some u ← delta? entry | return t
      view u.headBeta
    | some ``DAG.Grow.done => withLocalDeclD `env (mkConst ``Kernel.Env) fun z => do
      let next := (mkApp2 k z s).headBeta
      let result ← view next
      return result.replaceFVar z e
    | some ``DAG.Grow.part | some ``DAG.Grow.put =>
      let (n,x) := if p.isAppOf ``DAG.Grow.part then (xs[0]!,xs[1]!) else (mkRawNatLit 32,xs[0]!)
      let bytes := mkApp2 (mkConst ``Tarn.bytesOf) n (word x)
      view (go xs.back! (mkApp2 (mkConst ``appendPiece) e bytes))
    | some ``DAG.Grow.raw =>
      let bytes := mkApp3 (mkConst ``Tarn.bytesAt) (mkApp (mkConst ``Tarn.Call.data) (mkApp (mkConst ``TxCall.toCall) cd)) (word xs[0]!) (word xs[1]!)
      view (go xs.back! (mkApp2 (mkConst ``appendPiece) e bytes))
    | some ``DAG.Grow.poke =>
      let at_ := mkApp2 (mkConst ``Nat.mul) (mkRawNatLit 32) (word xs[1]!)
      let bytes := mkApp2 (mkConst ``Tarn.bytesOf) (mkRawNatLit 32) (word xs[4]!)
      let bs := mkApp3 (mkConst ``DAG.splice) (mkApp arr xs[0]!) at_ bytes
      let all := mkApp3 (mkConst ``DAG.setRegion) arr xs[0]! bs
      view (go xs.back! (mkApp2 (mkConst ``DAG.refill) e all))
    | some ``DAG.Grow.peek =>
      let x := mkApp2 (mkConst ``DAG.cellOf) (mkApp arr xs[0]!) (word xs[1]!)
      view (go xs.back! (mkApp3 (mkConst ``DAG.bindWord) e xs[4]! x))
    | some ``DAG.Grow.read =>
      let x := mkAppN (mkConst ``DAG.Read.get) #[cd,s,ex,(mkApp v e).headBeta,xs[0]!]
      view (go xs.back! (mkApp3 (mkConst ``DAG.bindWord) e xs[1]! x))
    | _ => withLocalDeclD `env (mkConst ``Kernel.Env) fun z =>
        withLocalDeclD `leave (mkConst ``DAG.Tail) fun o =>
        withLocalDeclD `next (mkConst ``DAG.Tail) fun r => do
        let u ← withCanUnfoldPred (fun _ c =>
          pure (![ ``DAG.iterate, ``DAG.grow, ``_root_.ite ].contains c.name))
          (whnf (mkAppN (mkConst ``DAG.Grow.run) #[v,cd,ex,p,o,r,z,s]))
        let t := u.replaceFVars #[o,r,z] #[out,k,e]
        if u.getAppFn == o || u.getAppFn == r then return ← view t.headBeta
        return t
  let prove (h : Expr) := do
    let checked ← hoist name (← mkEq lhs rhs) h
    if slice.limit != 0 && path != 1 then
      let cost := 1 + (← index.get) + (← h.numObjs) / 512
      slice.used.modify (· + cost)
      if (← slice.used.get) ≥ slice.limit then
        throw (.error .missing (.tagged `tarn.turns "more loop equations"))
    return checked
  -- Scalar loops and branches inside a table turn need the same
  -- treatment even if this particular continuation opens no table.
  let wide := (← lhs.numObjs) ≥ 192
  unless wide || (lhs.find? fun t => t.isAppOf ``DAG.grow || t.isAppOf ``DAG.iterate ||
      t.isAppOf ``_root_.ite).isSome do return ← prove (← mkEqRefl lhs)
  let a ← view lhs
  let b := ShareCommon.shareCommon' (← view rhs)
  if wide && a.getAppFn.isFVar && a.getAppFn == b.getAppFn then
    return ← prove (← compareFrame fresh (← IO.mkRef {}) a b)
  let loop := a.isAppOf ``DAG.grow || a.isAppOf ``DAG.iterate
  unless (loop || a.isAppOfArity ``_root_.ite 5) && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do
    return ← prove (← mkEqRefl lhs)
  let xs := a.getAppArgs
  let ys := b.getAppArgs
  let offset := if loop then 0 else 3
  -- Visit both subtrees before emitting any declarations for their
  -- parent. A batch may finish at either child and revisit the parent.
  let mut children := #[]
  for j in [offset:offset+2] do
    let x := xs[j]!
    let y := ys[j]!
    let n := if loop then (if a.isAppOf ``DAG.grow then 6 else 4) - 2 * j else 0
    let g ← forallBoundedTelescope (← inferType x) n fun args _ => do
      let mut g ← compareTurns slice (2*path + (j-offset)) (x.beta args) (y.beta args)
      -- Supply both functions explicitly. Inferring them by unification
      -- reduces the very iterators that this comparison keeps abstract.
      for i in (List.range args.size).reverse do
        let v := args[i]!
        let l := x.beta args[:i]
        let r := y.beta args[:i]
        let t ← inferType v
        let family := mkLambda `_ .default t (← inferType (mkApp l v))
        g := mkApp5 (mkConst ``funext [1,1]) t family l r (← mkLambdaFVars #[v] g)
      return g
    children := children.push g
  -- A test can refer to an earlier table read. Comparing it as
  -- part of the parent would retain its entire arithmetic reduction
  -- alongside the proofs of both continuations.
  let mut h ← if !loop && xs[1]!.isAppOfArity ``Eq 3 && ys[1]!.isAppOfArity ``Eq 3 &&
      (xs[1]!.getArg! 0).isConstOf ``Nat && (ys[1]!.getArg! 0).isConstOf ``Nat then do
    let p := xs[1]!
    let q := ys[1]!
    let memo ← IO.mkRef {}
    let mut eq ← mkEqRefl (mkApp p.getAppFn (mkConst ``Nat))
    for i in [1:3] do
      eq ← mkCongr eq (← compareFrame fresh memo (p.getArg! i) (q.getArg! i))
    pure (mkApp6 (mkConst ``sameTest) xs[0]! p q xs[2]! ys[2]! eq)
  else mkEqRefl (mkAppN a.getAppFn xs[:offset])
  for g in children do h ← mkCongr h g
  for z in xs[offset+2:] do h ← mkCongrFun h z
  prove h

/-- On large entries, serialize the source action proof before checking
    its loop equations against the trie. The importing module applies
    the theorem to the same four arguments as the unsplit proof. -/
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
  Meta.resetCache
  let body := link ++ `actions
  let staged := (← getEnv).contains body && !bodyOnly
  let (graph,ok,lists) ← if staged then
      pure (mkConst (name ++ `read.graph),mkConst (name ++ `read.valid),none)
    else do
      let (graph,ok,lists) ← addGraph (name ++ `read)
      pure (graph,ok,some lists)
  let proof ← withLocalDeclD `cd (mkConst ``TxCall) fun cd => do
    withLocalDeclD `hash (← mkArrow (toTypeExpr (List Nat)) (mkConst ``Nat)) fun hash =>
    withLocalDeclD `eq (mkApp2 (mkConst ``DAG.Represents) cd hash) fun eq =>
    withLocalDeclD `pre (mkConst ``Own) fun pre => do
      let data := mkApp3 (mkConst ``Extra.mk) nil ((image.map mkConst).getD nil)
        ((words.map fun n => mkApp2 (mkConst ``ownData) n cd).getD nil)
      let run := (← delta? (mkAppN (mkConst ``DAG.sourceRun) #[read,graph,cd,hash,pre,data])).map (·.headBeta)
      Meta.resetCache
      let args := #[cd,hash,eq,pre]
      let h ← match lists with
        | none => pure (mkAppN (mkConst body) args)
        | some l => linkAction cd hash eq l pre lhs (run.map ({run := ·, part := link, doors, whole}))
      if bodyOnly then return ← mkLambdaFVars args h
      let h ← if let some target := run then do
          let mid := (← inferType h).appArg!
          if (mid.find? (·.isAppOf ``DAG.grow)).isSome then
            let h ← if staged then pure h else hoist (← unused (link ++ `body)) (← inferType h) h
            let slice : TurnSlice := { base := link ++ `turn, used := ← IO.mkRef 0,
                                       limit := (← getOptions).get `tarn.turnLimit 0 }
            pure (eqTrans (mkApp2 lhs cd pre) mid target h (← compareTurns slice 1 mid target))
          else pure h
        else pure h
      mkLambdaFVars args h
  if bodyOnly then
    discard <| hoist body (← inferType proof) proof
    return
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

/-- For a large lifted entry, check the equation in the importing module.
    The graph is already available to the exporter. The bytecode proof
    still has to use the checked equation for the original declaration. -/
initialize pendingLinks : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

def finishLink (name : Name) : CommandElabM Unit := do
  let env ← getEnv
  if (pendingLinks.getState env).contains name && !env.contains (name ++ `stdCore) then
    finishEntry name (name ++ `specialized) (name ++ `link) #[]

elab "tx_actions " f:ident : command => withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let env ← getEnv
  if (pendingLinks.getState env).contains name && !env.contains (name ++ `link.actions) then
    liftTermElabM <| withCurrHeartbeats <|
      linkEntry name (name ++ `specialized) (name ++ `link) #[] (bodyOnly := true)

/-- Check a bounded batch of turns. A later module imports the completed
    equations, skipping their entire subtrees. Only the last invocation
    can produce the equation for the entry itself. -/
elab "tx_turns " f:ident : command => withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  withScope (fun s => {s with opts := s.opts.set `tarn.turnLimit 512}) do
    try finishLink name catch
      | .error at_ m =>
        unless m.hasTag (· == `tarn.turns) do throw (.error at_ m)
        logInfo m!"Tx more turns {← getMainModule}"
      | e => throw e

elab "tx_link " f:ident : command => withRoom (serial := true) do
  finishLink (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f)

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
  let staged := (sourceStage (← getEnv) name).isSome
  let lowered := staged && (← getEnv).contains (name ++ `specialized)
  let source ← if lowered then pure (name ++ `specialized) else if used.any wrappers.contains || [``View.toTx,``Query.toTx,``liftM,``ForIn.forIn,``Core.tableGet,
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
  -- Check the final specialization and the reified arms in separate
  -- processes. Reification starts with the checked specialized constant.
  if !lowered && (sourceStage (← getEnv) name).isSome then return
  liftTermElabM <| withCurrHeartbeats <| checkControl source
  let normalized := mkIdent (`_root_ ++ source)
  let ap := mkIdent (`_root_ ++ name ++ `ap)
  let numbers := doors.map fun d => (quote d.selector : TSyntax `num)
  let methods := doors.map fun d => (⟨d.at_⟩ : Ident)
  elabCommand (← `(set_option maxRecDepth 131072 in def $ap : DAG.Arms := ordered_ap% $normalized [$[$numbers $methods],*]))
  if (← get).messages.hasErrors then return
  let size ← liftTermElabM <| withCurrHeartbeats <| addRead (name ++ `read) (name ++ `ap)
  unless (← get).messages.hasErrors do
    if create then
      -- Wrappers are normalized before, by tx_constructor.
      unless source == name do throwError "use tx_constructor for typed constructor arguments"
      if (← liftTermElabM <| embedded (← getConstInfo source).value!).isSome then
        throwError "a constructor cannot embed initcode, its image is the runtime"
      liftTermElabM <| linkCreate name source
      return
    if (staged || size > 8 * lookups) && doors.isEmpty && link.isNone &&
        liftedEntry info.value then
      modifyEnv fun env => pendingLinks.addEntry env name
      return
    finishEntry name source (link.getD (name ++ `link)) doors

/-- Continue only an entry suspended by the reader in an imported module. -/
elab "tx_continue " f:ident : command => withRoom (serial := true) do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let env ← getEnv
  if (sourceStage env name).isSome && !env.contains (name ++ `read) then
    readEntry f

elab "plain_kernel " f:ident : command => withRoom (readEntry f) (serial := true)

/-- The bytes that have to follow the code of an entry, for the exporter. -/
elab "embedded_image% " f:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let image ← if (pendingLinks.getState (← getEnv)).contains name then
      embedded (← getConstInfo (name ++ `specialized)).value!
    else DAG.runImage (name ++ `stdCore)
  return match image with
    | some c => mkConst c
    | none => toExpr ([] : List Nat)

end Tarn.Read

namespace Tarn.Tx.DAG.Resume
open Lean

/-- Data records the checks while it traverses the program. A sibling
    elaborates just its own declarations, without finding the split points
    again. Every proof term goes through the usual kernel checks. -/
inductive Job where
  | command (c : Syntax)
  | valid (name : Name) (nodes graph : Expr) (size : Nat)

structure Scheduled where
  space : Name
  weight : Nat
  index : Nat
  job : Job

initialize jobs : SimplePersistentEnvExtension Scheduled (Array Scheduled) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }

end Tarn.Tx.DAG.Resume
