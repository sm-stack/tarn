import Adder.Core
import Adder.Surface.SurfaceAbi

namespace Adder.Surface.Forward
open Lean Elab Term Meta Parser.Term

-- Reassignments refer to binding identities. A later let with the same
-- spelling cannot add a field to an outer loop or overwrite its output.
private inductive Stmt where
  | bind (id : Ident) (ty : Option Term) (value : Term) (arrow mutable : Bool)
  | expect (id : Ident) (action alt : Term) (revert : Bool)
  | unpack (ids : Array Ident) (value : Term) (arrow : Bool)
  | abort (err : Term)
  | assign (id : Ident) (value : Term) (arrow : Bool)
  | store (id : Ident) (index value : Term)
  | guard (ok data : Term)
  | cond (p : Term) (yes no : List Stmt)
  | loop (i : Ident) (count : Term) (body : List Stmt)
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
  if s.isIdent then
    for (n, id, _) in env do
      if n.isPrefixOf s.getId then
        return mkIdentFrom s { extractMacroScopes id.getId with name := s.getId }.review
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

private partial def parseBlock (env : Env) (block : DoSeq) (inside : Bool)
    (tail := true) : TermElabM (List Stmt) := do
  let mut env := env
  let mut out : Array Stmt := #[]
  let elems := getDoElems block
  for elem in elems, index in [:elems.size] do
    let last := tail && index + 1 == elems.size
    let s := elem.raw
    let term := fun x => (⟨resolve env x⟩ : Term)
    let arrow := s.isOfKind ``doLetArrow || s.isOfKind ``doReassignArrow
    let decl := s.isOfKind ``doLet || s.isOfKind ``doLetArrow
    if decl || s.isOfKind ``doReassign || arrow then
      let d := if decl then (if arrow then s[3] else s[3][0]) else s[0]
      let lhs := if d.isOfKind ``letPatDecl || arrow then d[0] else d[0][0]
      let rhs ← if arrow then arrowRhs d[3] else pure ⟨d[4]⟩
      let v := term rhs.raw
      if decl && arrow && lhs.isOfKind ``app && lhs[0].getId == `some &&
          lhs[1].getNumArgs == 1 && lhs[1][0].isIdent then
        let #[alt] := getDoElems ⟨d[4][1]⟩ | throwErrorAt s "adder_do: expected | revert! error"
        let revert := alt.raw[0].getAtomVal == "revert!"
        unless revert || (!inside && tail && alt.raw.isOfKind ``doReturn && alt.raw[1].getNumArgs == 1) do
          throwErrorAt alt "adder_do: expected revert! or a tail return"
        let x := lhs[1][0]
        let id ← fresh ⟨x⟩
        out := out.push (.expect id v (term (if revert then alt.raw[1] else alt.raw[1][0])) revert)
        env := (x.getId,id,false) :: env
        if d[4][2].getNumArgs != 0 then
          out := out ++ (← parseBlock env ⟨d[4][2][0]⟩ inside tail).toArray
      else if decl && lhs.isOfKind ``Lean.Parser.Term.tuple then
        let `(($first, $others,*)) := (⟨lhs⟩ : Term) | throwErrorAt lhs "adder_do: expected tuple"
        let mut ids := #[]
        for x in #[first] ++ others.getElems do
          unless x.raw.isIdent do throwErrorAt x "adder_do: expected tuple variable"
          let id ← fresh ⟨x.raw⟩
          ids := ids.push id
          env := (x.raw.getId,id,false) :: env
        out := out.push (.unpack ids v arrow)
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
      unless s[1].getNumArgs == 1 && f[0].getNumArgs == 0 && r[1].isNatLit? == some 0 &&
          r[2].getAtomVal == ":" && r.getNumArgs == 5 && (f[1].isIdent || f[1].isOfKind ``hole) &&
          s[2].getNumArgs == 0 && s[3].getNumArgs == 0 do
        throwErrorAt s "adder_do: expected for i in [0:n] do"
      let i ← fresh (if f[1].isIdent then ⟨f[1]⟩ else mkIdent `_i)
      let localEnv := if f[1].isIdent then (f[1].getId,i,false) :: env else env
      out := out.push (.loop i (term r[3]) (← parseBlock localEnv ⟨s[5]⟩ true))
    else if s.isOfKind ``doIf && s[1].isOfKind ``doIfProp && s[1][0].getNumArgs == 0 &&
        s[4].getNumArgs == 0 then
      let yes ← parseBlock env ⟨s[3]⟩ inside last
      let no ← if s[5].getNumArgs == 0 then pure [] else parseBlock env ⟨s[5][1]⟩ inside last
      out := out.push (.cond (term s[1][1]) yes no)
    else if s.isOfKind ``doBreak then
      unless inside do throwErrorAt s "adder_do: break outside a loop"
      out := out.push .stop
    else if s.isOfKind ``doReturn then
      if inside then throwErrorAt s "adder_do: return inside a loop is unsupported, use break"
      unless last do throwErrorAt s "adder_do: return must be in tail position"
      out := out.push (.result (← if s[1].getNumArgs == 0 then `(()) else pure (term s[1][0])))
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
    | .loop _ _ body => assignedVars body ++ acc
    | .cond _ a b => assignedVars a ++ assignedVars b ++ acc
    | _ => acc) []

private partial def breaks (xs : List Stmt) : Bool :=
  xs.any fun s => match s with
    | .stop => true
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

initialize pureHelpers : TagAttribute ←
  registerTagAttribute `adder_pure "bounded arithmetic helper usable in adder_do"

-- Only these primitive heads are opaque leaves. A tagged definition must
-- itself be a closed arithmetic tree. In particular a tag does not admit
-- an unbounded recursion or a call to an arbitrary reduction procedure.
private def primitive (n : Name) : Bool :=
  [``Bytes8.counter, ``keyNibble, ``pathBits, ``lane16, ``Adder.wmulmod, ``Adder.waddmod, ``Adder.wclz, ``Adder.wnot, ``stringPayload,
   ``Adder.wordBytes, ``Adder.sarW, ``Adder.sdivW, ``Option.some, ``Option.none, ``panicPayload, ``Adder.wadd, ``Adder.wsub, ``Adder.wmul, ``Adder.wdiv, ``Adder.wmod, ``Adder.wexp,
   ``Adder.wand, ``Adder.wor, ``Adder.wxor, ``Adder.wshl, ``Adder.wshr, ``Adder.weq, ``Adder.wlt,
   ``Adder.wiszero, ``Adder.choose, ``Checked.Operand.pack, ``Checked.Operand.val,
   ``Word256.val, ``IntN.val, ``IntN.ofWord, ``U256.max, ``Bool.true, ``Bool.false, ``Bool.not,
   ``Prod, ``Nat.add, ``Nat.mul, ``Nat.sub, ``Nat.div, ``Nat.mod, ``Nat, ``Bool, ``OfNat.ofNat,
   ``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod].contains n

def checkHelper (env : Environment) (n : Name) : Nat → MetaM Unit
  | 0 => throwError "adder_do: pure helper depth exceeded at '{n}'"
  | fuel+1 => do
    Lean.Core.checkMaxHeartbeats "adder_do"
    if isStructure env n || primitive n || Read.plainFn.hasTag env n || (env.getProjectionFnInfo? n).isSome then return
    if let some (.ctorInfo info) := env.find? n then
      if isStructure env info.induct then return
    unless pureHelpers.hasTag env n do
      throwError "adder_do: unsupported pure helper '{n}', mark arithmetic definitions @[adder_pure]"
    let some (.defnInfo d) := env.find? n | throwError "adder_do: expected a definition"
    for c in d.value.getUsedConstants do
      if let some i := env.getModuleIdxFor? c then
        if env.header.moduleNames[i.toNat]!.getRoot == `Init && (← isInstance c) then continue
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
    if !borrow && type.isAppOf ``Array && !frame then
      throwError "adder_do: non-linear array alias, use indexing or update the original array"
    let mut result := e
    if let some n := e.consumeMData.getAppFn.constName? then
      checkHelper env n 12
      if pureHelpers.hasTag env n then
        let fuel ← IO.mkRef 256
        result ← Meta.transform e (pre := fun x => do
          let some c := x.getAppFn.constName? | return .continue
          unless pureHelpers.hasTag env c && !primitive c do return .continue
          let left ← fuel.get
          if left == 0 then throwError "adder_do: pure helper expansion budget exceeded"
          fuel.set (left - 1)
          let some v ← unfoldDefinition? x | throwError "adder_do: cannot expand '{c}'"
          return .visit v)
    Lean.Core.checkMaxHeartbeats "adder_do"
    return result

elab "adder_scalar% " t:term:arg : term => operand t false
elab "adder_operand% " t:term:arg : term <= ty => operand t true ty

-- A closed expression grammar. No binders, macros with arbitrary control
-- flow or delayed effects are passed through as pure applications.
private inductive PureExpr where
  | atom (x : Term)
  | tuple (items : Array PureExpr) (ctor : Bool)
  | proj (op : Syntax) (x : PureExpr)
  | list (items : Array PureExpr)
  | app (fn : Ident) (args : Array PureExpr)
  | neg (x : PureExpr)
  | binary (op : Syntax) (left right : PureExpr)
  | typed (x : PureExpr) (ty : Term)
  | index (a : Ident) (i : PureExpr)
  | wrap (x : PureExpr)
  | action (x : PureExpr)
  | choice (p yes no : PureExpr)
  deriving Inhabited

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
  if let `([$items,*]) := x then return .list (← items.getElems.mapM expression)
  if s[0].getAtomVal == "unchecked" then
    let #[one] := getDoElems ⟨s[2]⟩ | throwError "adder_do: expected unchecked do return expression"
    unless one.raw.isOfKind ``doReturn do throwError "adder_do: expected unchecked do return expression"
    return .wrap (← expression ⟨one.raw[1][0]⟩)
  if s.isOfKind ``paren then return ← expression ⟨s[1]⟩
  if s.isOfKind ``typeAscription then return .typed (← expression ⟨s[1]⟩) ⟨s[3][0]⟩
  if s.isOfKind ``nestedAction then return .action (← expression (← arrowRhs s[1]))
  if s.isOfKind ``app && s[0].isIdent then
    return .app ⟨s[0]⟩ (← s[1].getArgs.mapM fun a => expression ⟨a⟩)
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

private abbrev Lifts := Array (Ident × Term)

private def chain (xs : Lifts) (k : Term) : TermElabM Term :=
  xs.foldrM (fun (i, x) rest => `(Adder.Core.seq (m := View) $x fun $i => $rest)) k

private def lifted (xs : Lifts) (x : Term) : TermElabM (Lifts × Term) := do
  let i ← fresh (mkIdent `_v)
  return (xs.push (i,x), i)

-- Each subtree returns its own ordered bindings. A lazy operand's
-- bindings are consumed inside its branch, never by its parent.
private partial def emit (e : PureExpr) (checked : Bool) (action := false) : TermElabM (Lifts × Term) := do
  match e with
  | .wrap x =>
    let (xs,v) ← emit x false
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
    return (#[], ← `(adder_scalar% $x))
  | .typed x ty =>
    let (xs, a) ← emit x checked
    return (xs, ← `(($a : $ty)))
  | .proj op x =>
    let (xs,v) ← emit x checked
    return (xs, ⟨op.setArg 0 v.raw⟩)
  | .tuple items ctor =>
    let mut xs := #[]
    let mut vs := #[]
    for item in items do
      let (ys,v) ← emit item checked
      xs := xs ++ ys
      vs := vs.push v
    let rest := vs.extract 1 vs.size
    return (xs, ← if ctor then `(⟨$vs,*⟩) else `(($(vs[0]!), $rest,*)))
  | .list items =>
    let mut xs := #[]
    let mut vs := #[]
    for item in items do
      let (ys, v) ← emit item checked
      xs := xs ++ ys
      vs := vs.push v
    return (xs, ← `([$vs,*]))
  | .app f args =>
    let mut xs := #[]
    let mut vs := #[]
    if f.getId == `List.flatMap && args.size == 2 then
      if let .atom g := args[0]! then
        if g.raw.getId == `Adder.wordBytes then
          let (ys,v) ← emit args[1]! checked
          return (ys, ← `(List.flatMap Adder.wordBytes $v))
    let env ← getEnv
    let borrow := action || (← resolveId? f).any fun e =>
      e.constName?.any (Read.plainFn.hasTag env)
    for a in args do
      let (ys, v) ← match a with
        | .atom x => if borrow && x.raw.isIdent then pure (#[], ← `(adder_operand% $x)) else emit a checked
        | _ => emit a checked
      xs := xs ++ ys
      vs := vs.push v
    if f.getId == `Array.replicate && vs.size == 2 then
      return ← lifted xs (← `(Adder.Core.arrNew $(vs[0]!) $(vs[1]!)))
    let app ← withRef f `($f $vs*)
    if action then return (xs, app)
    return (xs, ← `(adder_scalar% ($app)))
  | .index a i =>
    let (xs, j) ← emit i checked
    if let some f ← resolveId? a then
      if let some n := f.constName? then
        if (← getEnv).contains (n.appendAfter "_lt") then
          return ← lifted xs (← `(Adder.Core.tableGet $a $j))
    lifted xs (← `(Adder.Core.arrGet $a $j))
  | .action x =>
    let (xs, v) ← emit x true true
    match x with
    | .app f _ => if f.getId == `Array.replicate then return (xs,v) else lifted xs v
    | .atom .. => lifted xs v
    | _ => return (xs,v)
  | .choice p a b =>
    let (xs, c) ← emit p checked
    let (ys, v) ← emit a checked
    let (zs, w) ← emit b checked
    if ys.isEmpty && zs.isEmpty then return (xs, ← `(if $c then $v else $w))
    let yes ← chain ys (← `(Adder.Core.ret $v))
    let no ← chain zs (← `(Adder.Core.ret $w))
    lifted xs (← `(Adder.Core.branch $c $yes $no))
  | .neg x =>
    let (xs,v) ← emit x checked
    if checked then
      lifted xs (← `(Adder.Core.call (open scoped Adder.Surface.Forward.Math in
        Checked.Arithmetic.sub 0 $v)))
    else return (xs, ← `(- $v))
  | .binary op a b =>
    let sym := op[1].getAtomVal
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

private def valueOf (t : Term) (arrow := false) : TermElabM (Lifts × Term) := withRef t do
  let e ← expression t
  emit (if arrow then .action e else e) false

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

private partial def blockTerm (env : Array Ident) (stmts : List Stmt) (exit : Exit) : TermElabM Term := do
  let s :: rest := stmts | return ← leave exit
  let next := blockTerm env rest exit
  match s with
  | .stop => leave exit true
  | .abort err => `(Adder.Core.fail $err)
  | .expect id action err revert =>
    let (xs,v) ← valueOf action true
    if !revert then
      let no ← blockTerm env [.result err] exit
      return ← chain xs (← `(Adder.Core.caseOption (m := View) $v $no fun $id => $(← next)))
    chain xs (← `(Adder.Core.seq (m := View) (Adder.Core.expect $v $err) fun $id => $(← next)))
  | .unpack ids value arrow =>
    let (xs,v) ← valueOf value arrow
    chain xs (← `(Adder.Core.seq (m := View) (Adder.Core.ret $v) $(← resume ids (← next))))
  | .result t =>
    let (xs, v) ← if t.raw.isIdent then pure (#[], ← `(adder_operand% $t)) else valueOf t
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
    chain (xs ++ ys) (← `(Adder.Core.seq (m := View) (Adder.Core.arrSet $id $j $x) fun $id => $(← next)))
  | .assign id t arrow =>
    let (xs,v) ← valueOf t arrow
    chain xs (← `(let $id := ensure_type_of% $id "invalid reassignment" $v; $(← next)))
  | .bind id ty t arrow mutable =>
    let (xs,v) ← valueOf t arrow
    let body ← blockTerm (if mutable then env.push id else env) rest exit
    chain xs (← `(let $id $[: $ty]? := $v; $body))
  | .loop i count body =>
    let (xs,n) ← valueOf count
    let ids := fieldsOf env body
    let step ← resume ids (← blockTerm env body (.turn ids))
    let k ← resume ids (← next)
    chain xs (← `(Adder.Core.seq (m := View)
      (Adder.Core.forLoop $n $(← tuple ids) (fun $i => $step)) $k))
  | .cond p yes no =>
    let (xs,c) ← valueOf p
    if rest.isEmpty then
      return ← chain xs (← `(Adder.Core.branch (m := View) $c
        $(← blockTerm env yes exit) $(← blockTerm env no exit)))
    let assigned := fieldsOf env (yes ++ no)
    if breaks yes || breaks no then
      let .turn outer := exit | throwErrorAt p "adder_do: break outside a loop"
      -- A mutable local declared inside this turn can be changed on the
      -- continuing path. Keep it across seqStep, then drop it at the loop edge.
      let ids := outer ++ assigned.filter fun x => !outer.any (·.getId == x.getId)
      let out := Exit.turn ids
      let choice ← `(Adder.Core.branch (m := View) $c $(← blockTerm env yes out) $(← blockTerm env no out))
      let k ← resume ids (← blockTerm env rest out)
      let step ← `(Adder.Core.seqStep $choice $k)
      if ids.size == outer.size then return ← chain xs step
      let pat ← tuple ids
      chain xs (← `(Adder.Core.seq (m := View) $step fun
        | .cont $pat => $(← leave exit)
        | .brk $pat => $(← leave exit true)))
    else
      let out := Exit.join assigned
      let choice ← `(Adder.Core.branch (m := View) $c $(← blockTerm env yes out) $(← blockTerm env no out))
      chain xs (← `(Adder.Core.seq $choice $(← resume assigned (← next))))

elab "adder_do " block:doSeq : term <= expected => do
  let tree ← parseBlock [] block false
  let code ← blockTerm #[] tree .final
  let saved := instanceExtension.getState (← getEnv)
  let math := saved.instanceNames.foldl (fun acc n _ =>
    if n.getPrefix == `Adder.Surface.View && n.toString.endsWith "Nat" then acc.eraseCore n else acc) saved
  modifyEnv fun e => instanceExtension.modifyState e (fun _ => math)
  try
    let e ← elabTermEnsuringType code expected
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  finally
    modifyEnv fun e => instanceExtension.modifyState e (fun _ => saved)

end Adder.Surface.Forward
