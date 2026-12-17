import Adder.Core
import Adder.Surface.SurfaceAbi

namespace Adder.Surface.Forward
open Lean Elab Term Meta Parser.Term

-- Reassignments refer to binding identities. A later let with the same
-- spelling cannot add a field to an outer loop or overwrite its output.
private inductive Stmt where
  | bind (id : Ident) (ty : Option Term) (value : Term) (arrow mutable : Bool)
  | expect (id : Ident) (action alt : Term) (revert : Bool)
  | unpack (pat : Term) (value : Term) (arrow : Bool)
  | abort (err : Term)
  | assign (id : Ident) (value : Term) (arrow : Bool)
  | store (id : Ident) (index value : Term)
  | guard (ok data : Term)
  | cond (p : Term) (yes no : List Stmt)
  | tailCall (action : Term)
  | uncheckedBlock (body : List Stmt)
  | loop (i : Ident) (start count : Term) (body : List Stmt)
  | effect (stmt : DoElem)
  | stop
  | result (value : Term)
  deriving Inhabited

private abbrev Env := List (Name × Ident × Bool)

private def fresh (id : Ident) : TermElabM Ident := withFreshMacroScope do
  return mkIdentFrom id (← MonadQuotation.addMacroScope id.getId)

private def lookup (env : Env) (id : Syntax) : TermElabM Ident := withRef id do
  let some (_, x, true) := env.find? (·.1 == id.getId) |
    throwError "adder_do: cannot assign to immutable variable '{id}'"
  return x

private partial def resolve (env : Env) (s : Syntax) : Syntax := Id.run do
  -- Argument labels belong to the callee, even when a local shadows one.
  if s.isOfKind ``namedArgument then return s.setArg 3 (resolve env s[3])
  if s.isIdent then
    for (n, id, _) in env do
      if n.eraseMacroScopes.isPrefixOf s.getId.eraseMacroScopes && (extractMacroScopes n).scopes == (extractMacroScopes s.getId).scopes then
        return mkIdentFrom s { extractMacroScopes id.getId with name := s.getId.eraseMacroScopes }.review
  return s.modifyArgs (·.map (resolve env))

-- Lean parses an unparenthesized conditional after ← as a statement.
-- Restore its expression form without moving effects across the branches.
private partial def arrowRhs (s : Syntax) : TermElabM Term := withRef s do
  if s.isOfKind ``doExpr then return ⟨s[0]⟩
  if s.isOfKind ``doIf && s[1].isOfKind ``doIfProp && s[1][0].getNumArgs == 0 &&
      s[4].getNumArgs == 0 && s[5].getNumArgs != 0 then
    let arm := fun block => do
      let #[one] := getDoElems ⟨block⟩ | throwErrorAt block "adder_do: expected one branch expression"
      arrowRhs one.raw
    let c : Term := ⟨s[1][1]⟩
    let yes ← arm s[3]
    let no ← arm s[5][1]
    return ← `(if $c then $yes else $no)
  throwError "adder_do: expected an expression after ←"

private def patternNames (lhs : Syntax) : TermElabM Env := do
  let pat : Term := ⟨lhs⟩
  let args ← match pat with
    | `(($first, $others,*)) => pure (#[first] ++ others.getElems)
    | `(⟨$fields,*⟩) => pure fields.getElems
    | _ => throwErrorAt lhs "adder_do: expected a tuple or constructor pattern"
  let mut names := []
  for x in args do
    if x.raw.isOfKind ``hole then continue
    unless x.raw.isIdent do throwErrorAt x "adder_do: expected a pattern variable"
    let id ← fresh ⟨x.raw⟩
    names := (x.raw.getId,id,false) :: names
  return names

private def checkArrow (d lhs : Syntax) (decl : Bool) : TermElabM Unit := do
  if d[4].getNumArgs != 0 then
    throwErrorAt d[4][0] "adder_do: only a 'let some' binding supports a fallback after |"
  if !decl && lhs[1].getAtomVal == "[" then
    throwErrorAt lhs "adder_do: bind the action before storing its result"

private partial def parseBlock (env : Env) (block : DoSeq) (inside : Bool)
    (tail := true) (explicitCall := false) : TermElabM (List Stmt) := do
  let mut env := env
  let mut out : Array Stmt := #[]
  let elems := getDoElems block
  for elem in elems, index in [:elems.size] do
    let last := tail && index + 1 == elems.size
    let s := elem.raw
    let term := fun x => (⟨resolve env x⟩ : Term)
    let arrow := s.isOfKind ``doLetArrow || s.isOfKind ``doReassignArrow
    let decl := s.isOfKind ``doLet || s.isOfKind ``doLetArrow
    if s.isOfKind `Adder.Prelude.arrayWrite then
      out := out.push (.store (← lookup env s[0]) (term s[3]) (term s[6]))
    else if decl || s.isOfKind ``doReassign || arrow then
      let d := if decl then (if arrow then s[3] else s[3][0]) else s[0]
      let lhs := if d.isOfKind ``letPatDecl || arrow then d[0] else d[0][0]
      let rhs ← if arrow then arrowRhs d[3] else pure ⟨d[4]⟩
      let v := term rhs.raw
      let expectSome := !explicitCall && decl && arrow && lhs.isOfKind ``app && lhs[0].getId == `some &&
          lhs[1].getNumArgs == 1 && lhs[1][0].isIdent
      if !explicitCall && arrow && !expectSome then checkArrow d lhs decl
      if expectSome then
        let #[alt] := getDoElems ⟨d[4][1]⟩ | throwErrorAt s "adder_do: expected | revert! error"
        let revert := alt.raw[0].getAtomVal == "revert!"
        unless revert || (!inside && tail && alt.raw.isOfKind ``doReturn && alt.raw[1].getNumArgs == 1) do
          throwErrorAt alt "adder_do: expected revert! or a tail return"
        let x := lhs[1][0]
        let id ← fresh ⟨x⟩
        out := out.push (.expect id v (term (if revert then alt.raw[1] else alt.raw[1][0])) revert)
        env := (x.getId,id,false) :: env
        if d[4][2].getNumArgs != 0 then
          out := out ++ (← parseBlock env ⟨d[4][2][0]⟩ inside tail explicitCall).toArray
      else if !explicitCall && decl && arrow && lhs.isOfKind ``hole then
        -- Discard the result but sequence the action, including any failure.
        out := out.push (.bind (← fresh (mkIdent `_ignored)) none v true false)
      else if explicitCall && decl && (!lhs.isIdent || (arrow && d[4].getNumArgs != 0)) then
        out := out.push (.effect ⟨resolve env s⟩)
      else if decl && !lhs.isIdent then
        let names ← patternNames lhs
        out := out.push (.unpack ⟨resolve names lhs⟩ v arrow)
        env := names ++ env
      else if !decl && lhs[1].getAtomVal == "[" && lhs[0].isIdent then
        out := out.push (.store (← lookup env lhs[0]) (term lhs[2]) v)
      else
        unless lhs.isIdent && (arrow || d[1].getNumArgs == 0) do
          throwErrorAt s "adder_do: expected a variable name"
        if decl then
          let mutVar := s[1].getNumArgs != 0
          let id ← fresh ⟨lhs⟩
          let ty := d[if arrow then 1 else 2]
          out := out.push (.bind id (if ty.getNumArgs == 0 then none else some (term ty[0][1])) v arrow mutVar)
          env := (lhs.getId, id, mutVar) :: env
        else out := out.push (.assign (← lookup env lhs) v arrow)
    else if s.isOfKind ``doFor then
      let f := s[1][0]
      let r := f[3]
      unless s[1].getNumArgs == 1 && f[0].getNumArgs == 0 &&
          r[2].getAtomVal == ":" && r.getNumArgs == 5 && (f[1].isIdent || f[1].isOfKind ``hole) &&
          s[2].getNumArgs == 0 && s[3].getNumArgs == 0 do
        throwErrorAt s "adder_do: expected for i in [start:n] do"
      let i ← fresh (if f[1].isIdent then ⟨f[1]⟩ else mkIdent `_i)
      let localEnv := if f[1].isIdent then (f[1].getId,i,false) :: env else env
      let start ← if r[1].getNumArgs == 0 && r[1].isNone then `(0) else pure (term r[1])
      out := out.push (.loop i start (term r[3]) (← parseBlock localEnv ⟨s[5]⟩ true true explicitCall))
    else if s.isOfKind ``doIf && s[1].isOfKind ``doIfProp && s[1][0].getNumArgs == 0 &&
        s[4].getNumArgs == 0 then
      let yes ← parseBlock env ⟨s[3]⟩ inside last explicitCall
      let no ← if s[5].getNumArgs == 0 then pure [] else parseBlock env ⟨s[5][1]⟩ inside last explicitCall
      out := out.push (.cond (term s[1][1]) yes no)
    else if s.isOfKind ``doExpr && s[0][0].getAtomVal == "unchecked" then
      if explicitCall then
        throwErrorAt s "kernel_do: use open scoped Adder.Surface.Unchecked"
      out := out.push (.uncheckedBlock (← parseBlock env ⟨s[0][2]⟩ inside last explicitCall))
    else if last && !inside && s.isOfKind ``doExpr then
      out := out.push (.tailCall (term s[0]))
    else if s.isOfKind ``doBreak then
      unless inside do throwErrorAt s "adder_do: break outside a loop"
      out := out.push .stop
    else if s.isOfKind ``doReturn then
      if inside then throwErrorAt s "adder_do: return inside a loop is unsupported, use break"
      unless last || explicitCall do throwErrorAt s "adder_do: return must be in tail position"
      out := out.push (.result (← if s[1].getNumArgs == 0 then `(()) else pure (term s[1][0])))
    else if explicitCall then
      out := out.push (.effect ⟨resolve env s⟩)
    else if s[0].getAtomVal == "evmPanic!" then
      out := out.push (.abort (← `(panicPayload $(term s[1]))))
    else if s[0].getAtomVal == "revertString!" then
      let some msg := s[1].isStrLit? | throwErrorAt s "expected a string literal"
      out := out.push (.abort (← `($(quote (stringPayload msg)))))
    else if s[0].getAtomVal == "revert!" then
      out := out.push (.abort (term s[1]))
    else if s[0].getAtomVal == "require!" then
      out := out.push (.guard (term s[1]) (← if s.getNumArgs == 2 then `([]) else pure (term s[3])))
    else
      let keyword := s[0].getAtomVal.trimAscii.toString
      if keyword.isEmpty then throwErrorAt s "adder_do: unsupported statement"
      throwErrorAt s "adder_do: unsupported statement '{keyword}'"
  return out.toList

private partial def assignedVars (xs : List Stmt) : List Ident :=
  xs.foldr (fun s acc => match s with
    | .assign x .. | .store x .. => x :: acc
    | .loop _ _ _ body | .uncheckedBlock body => assignedVars body ++ acc
    | .cond _ a b => assignedVars a ++ assignedVars b ++ acc
    | _ => acc) []

private partial def breaks (xs : List Stmt) : Bool :=
  xs.any fun s => match s with
    | .stop => true
    | .uncheckedBlock body => breaks body
    | .cond _ a b => breaks a || breaks b
    | _ => false

-- Only in the generated arithmetic application. There is no new HAdd.
namespace Math
scoped instance : Checked.Arithmetic Nat where
  add x y := .ok (x+y)
  sub x y := .ok (x-y)
  mul x y := .ok (x*y)
  div x y := .ok (x/y)
  mod x y := .ok (x%y)
scoped instance : Checked.Arithmetic Word where
  add x y := .ok (x+y)
  sub x y := .ok (x-y)
  mul x y := .ok (x*y)
  div x y := .ok (x/y)
  mod x y := .ok (x%y)
end Math

-- Check tagged arithmetic trees recursively, stopping only at language
-- primitives and library leaves registered at their definitions.
private def primitive (env : Environment) (n : Name) : Bool :=
  leafHelpers.hasTag env n ||
  [``Surface.foldRange, ``Surface.mapRange, ``View.byteAt, ``ChainCtx, ``CallCtx,
   ``_root_.ite, ``Array.size, ``Call.word, ``Adder.Word256.read, ``Adder.currentCall, ``Adder.wmulmod,
   ``Adder.waddmod, ``Adder.wclz, ``Adder.wnot, ``stringPayload, ``Adder.wordBytes, ``Adder.sltW,
   ``Adder.sarW, ``Adder.sdivW, ``Option.some, ``Option.none, ``panicPayload, ``Adder.wadd,
   ``Adder.wsub, ``Adder.wmul, ``Adder.wdiv, ``Adder.wmod, ``Adder.wexp, ``Adder.wand, ``Adder.wor,
   ``Adder.wxor, ``Adder.wshl, ``Adder.wshr, ``Adder.weq, ``Adder.wlt, ``Adder.wiszero, ``Adder.choose,
   ``Checked.Operand.pack, ``Checked.Operand.val, ``Word256.val, ``IntN.val, ``IntN.ofWord, ``U256.max,
   ``Bool.true, ``Bool.false, ``Bool.not, ``decide, ``LE.le, ``LT.lt, ``BEq.beq, ``bne, ``Bool.toNat,
   ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor,
   ``MulMod.mulmod, ``Adder.keccak, ``Adder.keccakOf, ``Adder.keccakBytes, ``Adder.arrBytes, ``Adder.dataBytes,
   ``GetElem?.getElem!, ``List, ``List.toArray, ``List.cons, ``List.nil,
   ``Prod, ``Nat.add, ``Nat.mul, ``Nat.sub, ``Nat.div, ``Nat.mod,
   ``Nat, ``Bool, ``OfNat.ofNat,
   ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod].contains n

def checkHelper (env : Environment) (n : Name) : Nat → MetaM Unit
  | 0 => throwError "adder_do: pure helper depth exceeded at '{n}'"
  | fuel+1 => do
    Lean.Core.checkMaxHeartbeats "adder_do"
    if let some (.defnInfo d) := env.find? n then
      if d.hints == .abbrev && d.type.isConstOf ``Nat then return
    if isStructure env n || primitive env n || Read.plainFn.hasTag env n || (env.getProjectionFnInfo? n).isSome then return
    if let some (.ctorInfo info) := env.find? n then
      if isStructure env info.induct then return
    -- Lean elaborates tuple lets to generated matchers. Check their bodies
    -- too, allowing only product elimination in addition to the usual leaves.
    let matcher := isMatcherCore env n
    unless pureHelpers.hasTag env n || matcher do
      throwError "adder_do: unsupported pure helper '{n}', mark arithmetic definitions @[pure]"
    let some (.defnInfo d) := env.find? n | throwError "adder_do: expected a definition"
    for c in d.value.getUsedConstants do
      if matcher && c == ``Prod.casesOn then continue
      if let some i := env.getModuleIdxFor? c then
        if [`Init, `Adder.Surface.Types, `Adder.Surface.PreludeSpec].any (·.isPrefixOf env.header.moduleNames[i.toNat]!) &&
            (← isInstance c) then continue
      checkHelper env c fuel

-- Check before reducing a user's definition. A frame application can
-- produce an array. Binding a second name to an existing array cannot.
private def operand (t : Term) (borrow : Bool) (expected : Option Expr := none) : TermElabM Expr := withRef t do
  let ctx ← readThe Lean.Core.Context
  let cap := (← IO.getNumHeartbeats) - ctx.initHeartbeats + 10000000
  let limit := if ctx.maxHeartbeats == 0 then cap else min cap ctx.maxHeartbeats
  withTheReader Lean.Core.Context (fun c => { c with maxHeartbeats := limit }) do
    let e ← elabTerm t expected
    let type ← withReducible <| whnf (← instantiateMVars (← inferType e))
    let env ← getEnv
    let frame := e.consumeMData.isApp && e.consumeMData.getAppFn.constName?.any (Read.plainFn.hasTag env)
    if !borrow && type.isAppOf ``Array && !frame && !e.consumeMData.isAppOf ``Surface.mapRange then
      throwError "adder_do: non-linear array alias, use indexing or update the original array"
    let mut result := e
    if let some n := e.consumeMData.getAppFn.constName? then
      checkHelper env n 12
      -- Keep record projections shared. The reader unfolds checked record helpers
      -- on demand, avoiding repeated reduction of every field in a nested record.
      let recordType := fun (t : Expr) => t.getAppFn.constName?.any (isStructure env)
      if pureHelpers.hasTag env n && !recordType type &&
          !(← e.getAppArgs.anyM fun a => do return recordType (← inferType a)) then
        let fuel ← IO.mkRef 256
        result ← Meta.transform e (pre := fun x => do
          let some c := x.getAppFn.constName? | return .continue
          unless pureHelpers.hasTag env c && !primitive env c do return .continue
          let left ← fuel.get
          if left == 0 then throwError "adder_do: pure helper expansion budget exceeded"
          fuel.set (left - 1)
          let some v ← unfoldDefinition? x | throwError "adder_do: cannot expand '{c}'"
          return .visit v)
    Lean.Core.checkMaxHeartbeats "adder_do"
    return result

elab "adder_proof% " t:term:arg : term <= ty => do
  unless ← isProp ty do throwError "adder_do: expected a proposition"
  elabTermEnsuringType t ty

elab "adder_scalar% " t:term:arg : term => operand t false
elab "adder_operand% " t:term:arg : term <= ty => operand t true ty

-- A closed expression grammar. No binders, macros with arbitrary control
-- flow or delayed effects are passed through as pure applications.
private inductive PureExpr where
  | atom (x : Term)
  | tuple (items : Array PureExpr) (ctor : Bool)
  | proj (op : Syntax) (x : PureExpr)
  | collection (items : Array PureExpr) (array : Bool)
  | proof (t : Term)
  | lambda (ids : Array Ident) (body : PureExpr)
  | words (x : Term)
  | named (arg : Syntax) (value : PureExpr)
  | cursor (fn : Term) (args : Array PureExpr)
  | app (fn : Ident) (args : Array PureExpr)
  | neg (x : PureExpr)
  | binary (op : Syntax) (left right : PureExpr)
  | typed (x : PureExpr) (ty : Term)
  | index (a : Ident) (i : PureExpr)
  | wrap (x : PureExpr)
  | action (x : PureExpr)
  | choice (p yes no : PureExpr)
  deriving Inhabited

private def applicationExpr (expression : Term → TermElabM PureExpr) (x : Term) :
    TermElabM PureExpr := do
  let s := x.raw
  if s[0].getAtomVal == "unchecked" then
    let #[one] := getDoElems ⟨s[2]⟩ | throwError "adder_do: expected unchecked do return expression"
    unless one.raw.isOfKind ``doReturn do throwError "adder_do: expected unchecked do return expression"
    return .wrap (← expression ⟨one.raw[1][0]⟩)
  if s.isOfKind ``namedArgument then return .named s (← expression ⟨s[3]⟩)
  if s.isOfKind ``paren then return ← expression ⟨s[1]⟩
  if s.isOfKind ``typeAscription then return .typed (← expression ⟨s[1]⟩) ⟨s[3][0]⟩
  if s.isOfKind ``nestedAction then return .action (← expression (← arrowRhs s[1]))
  if s[0].getAtomVal == "Cursor.afterSelector" then return .atom x
  if s.isOfKind ``app && s[0][0].getAtomVal.startsWith "Cursor." then
    return .cursor ⟨s[0]⟩ (← s[1].getArgs.mapM fun a => expression ⟨a⟩)
  if s.isOfKind ``app && s[0].isIdent then
    return .app ⟨s[0]⟩ (← s[1].getArgs.mapM fun a => expression ⟨a⟩)
  if s.isOfKind `Adder.Prelude.arrayRead && s[0].isIdent then
    return .index ⟨s[0]⟩ (← expression ⟨s[3]⟩)
  if s.getNumArgs == 4 && s[1].getAtomVal == "[" then
    unless s[0].isIdent do throwErrorAt s[0] "adder_do: index a named array"
    return .index ⟨s[0]⟩ (← expression ⟨s[2]⟩)
  if let `(! $a) := x then return .app (mkIdent ``Bool.not) #[← expression a]
  if let `(- $a) := x then return .neg (← expression a)
  if let `(if $p then $a else $b) := x then
    return .choice (← expression p) (← expression a) (← expression b)
  if s.getNumArgs == 3 && ["+", "-", "*", "/", "%", "&&", "||", "==", "!=", "<", ">", "≤", "≥",
      "<=", ">=", "=", "≠", "&&&", "|||", "^^^", "<<<", ">>>"].contains s[1].getAtomVal then
    return .binary s (← expression ⟨s[0]⟩) (← expression ⟨s[2]⟩)
  throwError "adder_do: unsupported expression '{x}'"

private partial def expression (x : Term) : TermElabM PureExpr := withRef x do
  let s := x.raw
  if s.isIdent || s.isNatLit?.isSome || s.isStrLit?.isSome then return .atom x
  if s.isOfKind ``proj then return .proj s (← expression ⟨s[0]⟩)
  if let `(($a, $bs,*)) := x then return .tuple (← (#[a] ++ bs.getElems).mapM expression) false
  if let `(⟨$args,*⟩) := x then return .tuple (← args.getElems.mapM expression) true
  if let `(.$_id:ident) := x then return .atom x
  if s[2].getAtomVal == "[" && s[6].getAtomVal == "!" && s[0].isIdent then
    return .index ⟨s[0]⟩ (← expression ⟨s[3]⟩)
  if let `(()) := x then return .atom x
  if let `(fun $ids:ident* => $body) := x then return .lambda ids (← expression body)
  if s[0].getAtomVal == "returnWords!" && s[1].isNatLit?.isSome && s[2].isIdent then
    return .words x
  if s.isOfKind ``byTactic then return .proof x
  if let `([$items,*]) := x then return .collection (← items.getElems.mapM expression) false
  if let `(#[$items,*]) := x then return .collection (← items.getElems.mapM expression) true
  applicationExpr expression x

-- A branch arm, ascription or array read may denote either a value or
-- an action. Decide after elaboration, including through type aliases.
elab "adder_as_view% " t:term:arg : term <= ty => do
  let e ← elabTerm t none
  let actual ← instantiateMVars (← inferType e)
  let v ← exprToSyntax e
  -- Don't unify an untyped numeral with the monad itself.
  if !actual.isMVar then
    if ← isDefEq actual (mkApp (mkConst ``View) (← mkFreshTypeMVar)) then return e
    if ← isDefEq actual (mkApp (mkConst ``May [.zero]) (← mkFreshTypeMVar)) then
      return ← elabTermEnsuringType (← `(Adder.Core.call (m := View) $v)) ty
  elabTermEnsuringType (← `(Adder.Core.ret (m := View) $v)) ty

private abbrev Lifts := Array (Ident × Term)

private def chain (xs : Lifts) (k : Term) : TermElabM Term :=
  xs.foldrM (fun (i, x) rest => `(Adder.Core.seq (m := View) $x fun $i => $rest)) k

private def lifted (xs : Lifts) (x : Term) : TermElabM (Lifts × Term) := do
  let i ← fresh (mkIdent `_v)
  return (xs.push (i,x), i)

-- Each subtree returns its own ordered bindings. A lazy operand's
-- bindings are consumed inside its branch, never by its parent.
private partial def emitExpr (safe : Bool) (e : PureExpr) (checked : Bool)
    (action := false) (result := false) (scratch := false) : TermElabM (Lifts × Term) := do
  let emit := fun x c => emitExpr safe x c false false
  match e with
  | .wrap x =>
    let (xs,v) ← emitExpr false x false false result scratch
    return (xs, ← `((open scoped Adder.Surface.Unchecked in $v)))
  | .atom x =>
    if action || !x.raw.isIdent then return (#[], x)
    if x.raw.getId.isStr && x.raw.getId.getString! == "zeros" then
      if let some f ← resolveId? x then
        if let some n := f.constName? then
          if let some (.defnInfo info) := (← getEnv).find? n then
            if info.value.isAppOfArity ``Array.replicate 3 &&
                info.value.appArg!.nat? == some 0 &&
                (info.value.getArg! 1).isConstOf (n.getPrefix ++ `size) then
              return ← lifted #[] (← `(Adder.Core.arrNew $(mkIdent (n.getPrefix ++ `size)) (0 : Nat)))
    if result then return (#[], ← `(adder_operand% $x))
    return (#[], ← `(adder_scalar% $x))
  | .typed x ty =>
    let (xs, a) ← emitExpr safe x checked action result scratch
    return (xs, ← `(($a : $ty)))
  | .proj op x =>
    let (xs,v) ← emit x checked
    return (xs, ⟨op.setArg 0 v.raw⟩)
  | .tuple items ctor =>
    let mut xs := #[]
    let mut vs := #[]
    for item in items do
      let (ys,v) ← emitExpr safe item checked false (result || action)
      xs := xs ++ ys
      vs := vs.push v
    let rest := vs.extract 1 vs.size
    return (xs, ← if ctor then `(⟨$vs,*⟩) else `(($(vs[0]!), $rest,*)))
  | .lambda ids body =>
    let (xs,v) ← emit body false
    unless xs.isEmpty do throwError "adder_do: a pure callback cannot contain actions"
    return (#[], ← `(fun $ids:ident* => $v))
  | .words t =>
    unless result do throwErrorAt t "adder_do: expected returnWords! in a return value"
    return (#[], t)
  | .proof t =>
    unless result do throwErrorAt t "adder_do: expected a proof in a return value"
    return (#[], ← `(adder_proof% ($t)))
  | .collection items array =>
    let mut xs := #[]
    let mut vs := #[]
    for item in items do
      let (ys, v) ← emit item checked
      xs := xs ++ ys
      vs := vs.push v
    -- Closed literals normally become shared, read-only tables. A mutable
    -- binding needs fresh storage even when all elements are constants.
    if array && scratch then
      let size := quote vs.size
      let init ← if vs.isEmpty then `((0 : Nat)) else pure vs[0]!
      let (pre, buf) ← lifted xs (← `(Adder.Core.arrNew $size $init))
      let mut a := buf
      for i in [1:vs.size] do
        a ← `(Array.set! $a $(quote i) $(vs[i]!))
      return (pre, a)
    -- Bind the literal once before inlining a callee that reads it multiple times.
    if array then return ← lifted xs (← `(Adder.Core.ret #[$vs,*]))
    return (xs, ← `([$vs,*]))
  | .named .. => throwError "adder_do: named argument outside an application"
  | .cursor f args =>
    unless action do throwErrorAt f "adder_do: bind the cursor result with ←"
    let mut xs := #[]
    let mut vs := #[]
    for a in args do
      let (ys, v) ← emit a false
      xs := xs ++ ys
      vs := vs.push v
    lifted xs (← `($f $vs*))
  | .app f args =>
    let mut xs := #[]
    let mut vs := #[]
    if f.getId == `List.flatMap && args.size == 2 then
      if let .atom g := args[0]! then
        if g.raw.getId == `Adder.wordBytes then
          let (ys,v) ← emit args[1]! checked
          return (ys, ← `(List.flatMap Adder.wordBytes $v))
    let env ← getEnv
    -- Leave overloaded names to application elaboration. The selected
    -- helper is checked by operand once the argument types are known.
    let borrow := action || (← resolveGlobalName f.getId).any fun (n, _) =>
      Read.plainFn.hasTag env n || pureHelpers.hasTag env n || n == ``Adder.arrBytes
    let argument := fun a => do
      match a with
        | .atom x => emitExpr safe (.atom x) checked (result := borrow)
        | .tuple .. => emitExpr safe a checked (action := action)
        | _ => emit a checked
    for a in args do
      let (ys, v) ← match a with
        | .named arg x => do
          let (ys, v) ← argument x
          pure (ys, ⟨arg.setArg 3 v⟩)
        | _ => argument a
      xs := xs ++ ys
      vs := vs.push v
    if f.getId == `Array.replicate && vs.size == 2 then
      return ← lifted xs (← `(Adder.Core.arrNew $(vs[0]!) $(vs[1]!)))
    let app ← withRef f `($f $vs*)
    if action then return (xs, app)
    return (xs, ← `(adder_scalar% ($app)))
  | .index a i =>
    let (xs, j) ← emit i checked
    if !safe then return (xs, ← `($a[$j]!))
    if let some f ← resolveId? a then
      if let some n := f.constName? then
        if (← getEnv).contains (n.appendAfter "_lt") then
          return ← lifted xs (← `(Adder.Core.tableGet $a $j))
    lifted xs (← `(Adder.Core.arrGet $a $j))
  | .action x =>
    -- The primitive checks, cursor and allocation already bind their
    -- results. Sequence all other actions, even when the value is unused.
    let (xs, v) ← emitExpr safe x safe true
    match x with
    | .app f args =>
      if f.getId == `Array.replicate && args.size == 2 then return (xs,v)
      lifted xs v
    | .cursor .. => return (xs,v)
    | .binary .. | .neg .. | .typed .. | .index .. | .wrap .. =>
      lifted xs (← `(adder_as_view% ($v)))
    | .atom .. | .choice .. | .proj .. => lifted xs v
    | _ => throwError "adder_do: unsupported action after ←"
  | .choice p a b =>
    let (xs, c) ← emit p checked
    if action then
      -- Sequence each arm locally. In particular a discarded result must
      -- still run the selected call and propagate its revert.
      let arm := fun x => do
        let (ys, v) ← emitExpr safe x checked true
        chain ys (← `(adder_as_view% ($v)))
      return (xs, ← `(Adder.Core.branch (m := View) $c $(← arm a) $(← arm b)))
    let (ys, v) ← emit a checked
    let (zs, w) ← emit b checked
    if ys.isEmpty && zs.isEmpty then return (xs, ← `(if $c then $v else $w))
    let yes ← chain ys (← `(Adder.Core.ret $v))
    let no ← chain zs (← `(Adder.Core.ret $w))
    lifted xs (← `(Adder.Core.branch $c $yes $no))
  | .neg x =>
    let (xs,v) ← emit x safe
    if safe then
      lifted xs (← `(Adder.Core.call (open scoped Adder.Surface.Forward.Math in
        Checked.Arithmetic.sub 0 $v)))
    else return (xs, ← `(- $v))
  | .binary op a b =>
    let sym := op[1].getAtomVal
    -- Explicit word notation already selects wrapping arithmetic, even under ←.
    let checked := checked && ![`Adder.Surface.WordOps, `Adder.Prelude].contains op.getKind.getPrefix
    let (xs,v) ← emit a checked
    let (ys,w) ← emit b checked
    if !ys.isEmpty && (sym == "&&" || sym == "||") then
      let rhs ← chain ys (← `(Adder.Core.branch ($w : Bool)
        (Adder.Core.ret true) (Adder.Core.ret false)))
      let yes ← if sym == "&&" then pure rhs else `(Adder.Core.ret true)
      let no ← if sym == "||" then pure rhs else `(Adder.Core.ret false)
      return ← lifted xs (← `(Adder.Core.branch $v $yes $no))
    let ops := [("+", ``Checked.Arithmetic.add), ("-", ``Checked.Arithmetic.sub), ("*", ``Checked.Arithmetic.mul),
      ("/", ``Checked.Arithmetic.div), ("%", ``Checked.Arithmetic.mod)]
    if checked then
      if let some (_,fn) := ops.find? (·.1 == sym) then
        return ← lifted (xs ++ ys) (← `(Adder.Core.call (open scoped Adder.Surface.Forward.Math in
          $(mkIdent fn) $v $w)))
    -- Preserve explicit wrapping WordOps notation in pure expressions.
    -- Checked arithmetic above still dispatches on the operand type.
    if !checked then return (xs ++ ys, ⟨(op.setArg 0 v).setArg 2 w⟩)
    let term ← match sym with
      | "+" => `($v + $w)
      | "-" => `($v - $w)
      | "*" => `($v * $w)
      | "/" => `($v / $w)
      | "%" => `($v % $w)
      | "&&&" => `($v &&& $w)
      | "|||" => `($v ||| $w)
      | "^^^" => `($v ^^^ $w)
      | "<<<" => `($v <<< $w)
      | ">>>" => `($v >>> $w)
      | "<" => `($v < $w)
      | "==" => `($v == $w)
      | _ => pure (⟨(op.setArg 0 v).setArg 2 w⟩ : Term)
    return (xs ++ ys, term)

-- Nat.beq recurses on its arguments. Keep that test in a branch so the
-- reader sees the equality before the ABI encoder reduces Bool.toNat.
-- Nominal words already have a directly readable equality operation.
elab "adder_compare% " t:term:arg : term <= ty => do
  let e ← elabTermEnsuringType t (mkConst ``Bool)
  let cmp := (← instantiateMVars e).consumeMData
  if cmp.isAppOfArity ``Nat.beq 2 ||
      ((cmp.isAppOfArity ``BEq.beq 4 || cmp.isAppOfArity ``bne 4) &&
        (cmp.getArg! 0).isConstOf ``Nat) then
    elabTermEnsuringType (← `(Adder.Core.branch (m := View) $(← exprToSyntax e)
      (Adder.Core.ret true) (Adder.Core.ret false))) ty
  else
    elabTermEnsuringType (← `(Adder.Core.ret (m := View) $(← exprToSyntax e))) ty

private def lowerValue (safe : Bool) (t : Term) (arrow := false) (result := false)
    (scratch := false) : TermElabM (Lifts × Term) := withRef t do
  let e ← expression t
  emitExpr safe (if arrow then .action e else e) false false result scratch

private def tuple (ids : Array Ident) : TermElabM Term := do
  if ids.size == 1 then return ids[0]!
  let args := ids.map fun i => (⟨i.raw⟩ : Term)
  if ids.isEmpty then return ← `(())
  let tail := args.extract 1 args.size
  `(($(args[0]!), $tail,*))

private inductive Exit where
  | final
  | join (fields : Array Ident)
  | turn (fields : Array Ident)

private def leave (exit : Exit) (stop := false) : TermElabM Term := do
  match exit with
  | .final => `(Adder.Core.ret (m := View) ())
  | .join ids => `(Adder.Core.ret (m := View) $(← tuple ids))
  | .turn ids =>
    let st ← tuple ids
    if stop then `(Adder.Core.ret (m := View) (Adder.Core.LoopStep.brk $st))
    else `(Adder.Core.ret (m := View) (Adder.Core.LoopStep.cont $st))

private def resume (ids : Array Ident) (body : Term) : TermElabM Term := do
  if ids.isEmpty then return ← `(fun _ => $body)
  if ids.size == 1 then return ← `(fun $(ids[0]!) => $body)
  let pat ← tuple ids
  `(fun | $pat => $body)

private def fieldsOf (env : Array Ident) (xs : List Stmt) : Array Ident :=
  let assigned := assignedVars xs
  env.filter fun x => assigned.any (·.getId == x.getId)

private partial def lowerBlock (safe : Bool) (env : Array Ident) (stmts : List Stmt) (exit : Exit) : TermElabM Term := do
  let s :: rest := stmts | return ← leave exit
  let blockTerm := fun vars body out => lowerBlock safe vars body out
  let valueOf := fun t => lowerValue safe t false false
  let next := blockTerm env rest exit
  -- Both branches and scoped blocks can update outer locals or break
  -- out of the surrounding turn. Resume only on a continuing path.
  let joinBlock := fun (body : List Stmt) (build : Exit → TermElabM Term) => do
    let assigned := fieldsOf env body
    if !breaks body then
      let code ← build (.join assigned)
      return ← `(Adder.Core.seq (m := View) $code $(← resume assigned (← next)))
    let .turn outer := exit | throwError "adder_do: break outside a loop"
    -- A mutable local declared inside this turn can be changed on the
    -- continuing path. Keep it across seqStep, then drop it at the loop edge.
    let ids := outer ++ assigned.filter fun x => !outer.any (·.getId == x.getId)
    let out := Exit.turn ids
    let code ← build out
    let k ← resume ids (← blockTerm env rest out)
    let step ← `(Adder.Core.seqStep $code $k)
    if ids.size == outer.size then return step
    let pat ← tuple ids
    `(Adder.Core.seq (m := View) $step fun
      | .cont $pat => $(← leave exit)
      | .brk $pat => $(← leave exit true))
  match s with
  | .effect _ => unreachable!
  | .stop => leave exit true
  | .abort err => `(Adder.Core.fail $err)
  | .expect id action err revert =>
    let (xs,v) ← lowerValue safe action true
    if !revert then
      let no ← blockTerm env [.result err] exit
      return ← chain xs (← `(Adder.Core.caseOption (m := View) $v $no fun $id => $(← next)))
    chain xs (← `(Adder.Core.seq (m := View) (Adder.Core.expect $v $err) fun $id => $(← next)))
  | .tailCall action =>
    let (xs,v) ← emitExpr safe (← expression action) false true
    chain xs v
  | .uncheckedBlock body =>
    let wrap := fun (v : Term) => `((open scoped Adder.Surface.Unchecked in $v))
    if rest.isEmpty then return ← wrap (← lowerBlock false env body exit)
    joinBlock body fun out => do wrap (← lowerBlock false env body out)
  | .unpack pat value arrow =>
    let (xs,v) ← lowerValue safe value arrow
    chain xs (← `(Adder.Core.seq (m := View) (Adder.Core.ret $v) fun | $pat => $(← next)))
  | .result t =>
    let e ← expression t
    let (xs, v) ← emitExpr safe e false (result := true)
    if let .binary op .. := e then
      if ["==", "!="].contains op[1].getAtomVal then
        return ← chain xs (← `(adder_compare% ($v)))
    chain xs (← `(Adder.Core.ret (m := View) $v))
  | .guard ok data =>
    let (xs,c) ← valueOf ok
    -- Revert data must not smuggle a bind or a branching term past the grammar.
    let data ← if data.raw.isIdent then pure data
      else do
        let (ys, v) ← valueOf data
        unless ys.isEmpty do throwErrorAt data "adder_do: expected pure revert data"
        pure v
    chain xs (← `(Adder.Core.seq (m := View) (Adder.Core.req $c $data) fun _ => $(← next)))
  | .store id i v =>
    let (xs,j) ← valueOf i
    let (ys,x) ← valueOf v
    if !safe then return ← chain (xs ++ ys) (← `(let $id := Array.set! $id $j $x; $(← next)))
    chain (xs ++ ys) (← `(Adder.Core.seq (m := View) (Adder.Core.arrSet $id $j $x) fun $id => $(← next)))
  | .assign id t arrow =>
    let (xs,v) ← lowerValue safe t arrow (scratch := !arrow)
    chain xs (← `(let $id := ensure_type_of% $id "invalid reassignment" $v; $(← next)))
  | .bind id ty t arrow mutable =>
    let (xs,v) ← lowerValue safe t arrow (scratch := mutable && !arrow)
      (result := mutable && t.raw.isIdent && !env.any (·.getId == t.raw.getId))
    let body ← blockTerm (if mutable then env.push id else env) rest exit
    chain xs (← `(let $id $[: $ty]? := $v; $body))
  | .loop i start count body =>
    let (pre,lo) ← valueOf start
    let (xs,n) ← valueOf count
    let ids := fieldsOf env body
    let step ← resume ids (← blockTerm env body (.turn ids))
    let k ← resume ids (← next)
    let (n,step) ← if start.raw.isNatLit? == some 0 then pure (n,step) else do
      pure (← `($n - $lo), ← `(let $i := Adder.wadd $lo $i; $step))
    chain (pre ++ xs) (← `(Adder.Core.seq (m := View)
      (Adder.Core.forLoop $n $(← tuple ids) (fun $i => $step)) $k))
  | .cond p yes no =>
    let (xs,c) ← valueOf p
    if rest.isEmpty then
      return ← chain xs (← `(Adder.Core.branch (m := View) $c
        $(← blockTerm env yes exit) $(← blockTerm env no exit)))
    chain xs (← joinBlock (yes ++ no) fun out => do
      `(Adder.Core.branch (m := View) $c $(← blockTerm env yes out) $(← blockTerm env no out)))

-- A leading mutable initializer used only as loop state can go directly
-- into the loop. This keeps the first Core action visible to ABI lowering
-- without duplicating the initializer in the count, step or continuation.
private def initialState (e : Expr) : Expr := Id.run do
  let .letE _ _ init body _ := e.consumeMData | return e
  let seq := body.consumeMData
  unless seq.isAppOf ``Adder.Core.seq do return e
  let loop := seq.appFn!.appArg!.consumeMData
  unless loop.isAppOf ``Adder.Core.forLoop && loop.appFn!.appArg!.consumeMData == mkBVar 0 do return e
  if seq.appArg!.hasLooseBVar 0 || loop.appArg!.hasLooseBVar 0 || loop.appFn!.appFn!.hasLooseBVar 0 then
    return e
  return body.instantiate1 init

-- In a low-level kernel the caller supplies the Call explicitly (May),
-- or the computation is pure (Id). Keep the source operators, including
-- word arithmetic and unchecked array reads. Only straight-line actions
-- need Lean's monadic notation. Control and state come from the same
-- resolved syntax tree as View, before Lean can introduce a range loop.
private partial def returnsEarly (xs : List Stmt) : Bool :=
  xs.any fun
    | .result _ => true
    | .cond _ a b => returnsEarly a || returnsEarly b
    | _ => false

private partial def lowerExplicit (isId : Bool) (env : Array Ident) (xs : List Stmt)
    (exit : Exit) : TermElabM Term := do
  let finish := fun (stop : Bool) => do
    match exit with
    | .final => `(pure ())
    | .join ids => `(pure $(← tuple ids))
    | .turn ids =>
      if stop then `(pure (ForInStep.done $(← tuple ids)))
      else `(pure (ForInStep.yield $(← tuple ids)))
  let s :: rest := xs | return ← finish false
  let block := lowerExplicit isId env
  let next := block rest exit
  let sequence := fun (ids : Array Ident) (code : Term) => do
    let k ← resume ids (← next)
    if isId then `(Bind.bind (m := Id) $code $k) else `(Bind.bind (m := May) $code $k)
  match s with
  | .stop => finish true
  | .result v => `(do return $v)
  | .tailCall v => `(do ($v))
  | .effect e =>
    if rest.isEmpty && exit matches .final then `(do $e:doElem)
    else
      let k ← next
      `(do $e:doElem; ($k))
  | .bind id ty v arrow mutable =>
    let k ← lowerExplicit isId (if mutable then env.push id else env) rest exit
    if arrow then `(do let $id $[: $ty]? ← ($v); ($k))
    else `(do let $id $[: $ty]? := $v; ($k))
  | .assign id v arrow =>
    let k ← next
    if arrow then `(do let $id ← ($v); ($k))
    else `(do let $id := ensure_type_of% $id "invalid reassignment" $v; ($k))
  | .store id i v =>
    let k ← next
    `(do let $id := Array.set! $id $i $v; ($k))
  | .loop i lo hi body =>
    let ids := fieldsOf env body
    let step ← resume ids (← block body (.turn ids))
    let n ← if lo.raw.isNatLit? == some 0 then pure hi else `($hi - $lo)
    let count ← fresh (mkIdent `count)
    let remaining ← fresh (mkIdent `remaining)
    let top : Term := if lo.raw.isNatLit? == some 0 then count else hi
    let index ← `($top - min $remaining $count)
    let turn ← `(fun $remaining s => let $i := $index; ($step s))
    let init ← tuple ids
    let range ← if isId then `(Adder.Core.rangePure $count $init $turn)
      else `(Adder.Core.rangeMay $count $init $turn)
    `(let $count : Nat := $n; $(← sequence ids range))
  | .cond p yes no =>
    let choose := fun a b out => do
      let l ← block a out
      let r ← block b out
      `(do if $p then ($l) else ($r))
    if rest.isEmpty then return ← choose yes no exit
    if breaks (yes ++ no) || returnsEarly (yes ++ no) then
      return ← choose (yes ++ rest) (no ++ rest) exit
    let ids := fieldsOf env (yes ++ no)
    sequence ids (← choose yes no (.join ids))
  | _ => unreachable!

-- A countdown exposes its index as n - min remaining n. Inline that
-- index in simple turns, keeping it named across nested turns and stores.
-- Use binding identity after elaboration so shadowing cannot change n - i.
private def indices (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    unless x.isAppOfArity ``Core.rangeMay 4 || x.isAppOfArity ``Core.rangePure 4 do return .continue
    let count := x.getArg! 1
    let step := x.appArg!
    unless count.isFVar && step.isLambda && step.bindingBody!.isLambda do return .continue
    let some n := (← count.fvarId!.getDecl).value? | return .continue
    let body := step.bindingBody!.bindingBody!.consumeMData
    let .letE _ _ idx k _ := body | return .continue
    unless idx.isAppOfArity ``HSub.hSub 6 && idx.appFn!.appArg! == count &&
        idx.appArg!.isAppOfArity ``Min.min 4 do return .continue
    let used := k.getUsedConstants
    if k.hasLooseBVar 0 && (used.contains ``Core.rangeMay || used.contains ``Core.rangePure ||
        (used.contains ``_root_.ite && (used.contains ``Array.set! || used.contains ``throw))) then
      return .continue
    let turn ← lambdaTelescope step fun args t => do
      let t := t.consumeMData
      let val := t.letValue!
      withLocalDeclD `i t.letType! fun i => do
        let k := (t.letBody!.instantiate1 i).replace fun a =>
          if a.isAppOfArity ``HSub.hSub 6 && a.appArg! == i && a.appFn!.appArg! == n then some val.appArg!
          else if a == i then some val else none
        mkLambdaFVars args k
    return .done (mkApp x.appFn! turn))

elab:max "kernel_do " block:doSeq : term <= expected => do
  let ty ← instantiateMVars expected
  let isId := ty.isAppOf ``Id
  unless isId || ty.isAppOf ``May || ty.isAppOf ``Except do
    throwError "kernel_do requires a May, Id or Except return type"
  let tree ← parseBlock [] block false true true
  let e ← elabTermEnsuringType (← lowerExplicit isId #[] tree .final) expected
  synthesizeSyntheticMVarsNoPostponing
  indices (← instantiateMVars e)

-- A mutable binding can take ownership of a parameter only if the
-- continuation no longer uses it. Check binding identities after elaboration.
private def reusesArray : Expr → Bool
  | .letE _ ty value body _ =>
    ty.isAppOf ``Array && match value.consumeMData with
      | .fvar id => body.containsFVar id
      | .bvar i => body.hasLooseBVar (i + 1)
      | _ => false
  | _ => false

private def wrappingNatInstances : List Name :=
  [``View.instAddNat, ``View.instSubNat, ``View.instMulNat, ``View.instDivNat, ``View.instModNat,
   ``View.instAndOpNat, ``View.instOrOpNat, ``View.instXorOpNat, ``View.instShiftLeftNat,
   ``View.instShiftRightNat]

elab:max "adder_do " block:doSeq : term <= expected => do
  unless (← instantiateMVars expected).isAppOf ``View do
    throwError "adder_do requires a View return type; low-level May/Id kernels use kernel_do"
  let tree ← parseBlock [] block false
  let code ← lowerBlock true #[] tree .final
  let saved := instanceExtension.getState (← getEnv)
  let math := wrappingNatInstances.foldl Instances.eraseCore saved
  modifyEnv fun e => instanceExtension.modifyState e (fun _ => math)
  try
    let e ← elabTermEnsuringType code expected
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if (e.find? reusesArray).isSome then
      throwError "adder_do: non-linear array alias, use indexing or update the original array"
    return initialState e
  finally
    modifyEnv fun e => instanceExtension.modifyState e (fun _ => saved)

end Adder.Surface.Forward
