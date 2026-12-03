/-
Reads an ordinary Lean function as a kernel.

`plain_kernel f`, for a function `f` of numbers that returns a number or a
list of them, written with the operations of `Plain.lean`, `let` and other
such functions, declares

    f.expr     the body as an expression (`Expr.lean`), its parameters the
               calldata words at 4, 36, …
    f.link     the expression is the function, by unfolding alone
    f.kernel   the kernel its nodes are
    f.ordered  those nodes read only earlier nodes
    f.denote   `denote f.kernel cd = f (cd 4) (cd 36) …`

so that a theorem about `f.kernel`'s bytecode becomes one about `f`.

Nothing here is trusted: what it declares, Lean's kernel checks. It reads a
`let` of a number as a binding, a call of another function as that
function's body with its arguments bound first, and a number written without
variables as its value. It does not read recursion, pattern matching, or
values that are not numbers. It walks the body once and never substitutes
into it, so its work grows with the body and not with its square.
-/
import Lean
import Adder.Expr

namespace Adder.Read

open Lean Meta Elab Term Command

/-- The operations on words, each with the instruction it is. -/
def words : List (Name × Name) := [
  (``wadd, ``Op.add), (``wmul, ``Op.mul), (``wsub, ``Op.sub), (``wdiv, ``Op.div), (``wmod, ``Op.mod),
  (``waddmod, ``Op.addmod), (``wmulmod, ``Op.mulmod), (``wexp, ``Op.exp), (``wlt, ``Op.lt), (``weq, ``Op.eq),
  (``wiszero, ``Op.iszero), (``wand, ``Op.and), (``wor, ``Op.or), (``wxor, ``Op.xor), (``wnot, ``Op.not),
  (``wshl, ``Op.shl), (``wshr, ``Op.shr)]

/-- What the binders around a term are, the innermost last: for each the
    expression it is, and whether that is a field element. -/
abbrev Binders := Array (Expr × Bool)

def bool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

/-- The value of a number written without variables. -/
def literal? (e : Expr) : MetaM (Option Nat) := do
  if e.hasLooseBVars || e.hasFVar then return none
  unless (← whnfR (← inferType e)).isConstOf ``Nat do return none
  try some <$> unsafe evalExpr Nat (mkConst ``Nat) e catch _ => return none

/-- `f a₁ … aₙ` with its first argument computed from variables bound by a
    `let`, if it has one: so that reading `f`'s body in its place computes
    the argument once. -/
def bindArgument? (e : Expr) : Option Expr := do
  let args := e.getAppArgs
  let j ← args.findIdx? fun arg =>
    let arg := arg.consumeMData
    arg.hasLooseBVars && !arg.isBVar && !arg.isAppOf ``List.cons && !arg.isAppOf ``List.nil
  let under := (args.map (·.liftLooseBVars 0 1)).set! j (.bvar 0)
  return .letE `x (mkConst ``Nat) args[j]! (mkAppN e.getAppFn under) false

/-- A function's body where a call of another function stands: that
    function's body, its arguments bound first. -/
def inline (e : Expr) : MetaM Expr := do
  if let some bound := bindArgument? e then return bound
  let some body ← unfoldDefinition? e | throwError "the reader cannot read {e}"
  return body

/-- An expression of numbers as an `E`, and whether it is a field element.
    `depth` is the number of `let`s around it. -/
partial def reify (binders : Binders) (depth : Nat) (e : Expr) : MetaM (Expr × Bool) := do
  let e := e.consumeMData
  if let .bvar i := e then
    let some x := binders[binders.size - 1 - i]? | throwError "the reader does not know a variable"
    return x
  if let .letE _ type v b _ := e then
    unless type.consumeMData.isConstOf ``Nat do return ← reify binders depth (b.instantiate1 v)
    let (ev, field) ← reify binders depth v
    let (eb, kind) ← reify (binders.push (mkApp (mkConst ``E.var) (mkRawNatLit depth), field)) (depth + 1) b
    return (mkApp2 (mkConst ``E.let_) ev eb, kind)
  if let some n ← literal? e then
    return (mkApp (mkConst ``E.num) (mkRawNatLit n), false)
  let .const name _ := e.getAppFn | throwError "the reader cannot read {e}"
  let known := name == ``choose || name == ``fadd || name == ``fmul || name == ``fneg || words.any (·.1 == name)
  unless known do return ← reify binders depth (← inline e)
  let args ← e.getAppArgs.mapM (reify binders depth)
  -- A field operation takes a word as an operand to read as a field element.
  match name, args with
  | ``choose, #[(c, _), (x, kx), (y, ky)] => return (mkApp3 (mkConst ``E.ite) c x y, kx && ky)
  | ``fadd, #[(a, ka), (b, kb)] => return (mkApp4 (mkConst ``E.fadd) (bool !ka) (bool !kb) a b, true)
  | ``fmul, #[(a, ka), (b, kb)] => return (mkApp4 (mkConst ``E.fmul) (bool !ka) (bool !kb) a b, true)
  | ``fneg, #[(a, ka)] => return (mkApp2 (mkConst ``E.fneg) (bool !ka) a, true)
  | _, _ =>
    let some (_, op) := words.find? (·.1 == name) | throwError "{name} takes {args.size} numbers here"
    match args with
    | #[(a, _)] => return (mkApp2 (mkConst ``E.op1) (mkConst op) a, false)
    | #[(a, _), (b, _)] => return (mkApp3 (mkConst ``E.op2) (mkConst op) a b, false)
    | #[(a, _), (b, _), (c, _)] => return (mkApp4 (mkConst ``E.op3) (mkConst op) a b c, false)
    | _ => throwError "{name} takes {args.size} numbers here"

/-- The items of a list written out. -/
partial def listItems? (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (listItems? (e.getArg! 2)).map (e.getArg! 1 :: ·)
  else none

/-- A function's body as a `Prog`: its bindings, then a list of numbers or
    one number. -/
partial def reifyBody (binders : Binders) (depth : Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .letE _ type v b _ := e then
    unless type.consumeMData.isConstOf ``Nat do return ← reifyBody binders depth (b.instantiate1 v)
    let (ev, field) ← reify binders depth v
    let rest ← reifyBody (binders.push (mkApp (mkConst ``E.var) (mkRawNatLit depth), field)) (depth + 1) b
    return mkApp2 (mkConst ``Prog.let_) ev rest
  let ret (items : List Expr) : MetaM Expr := do
    let outs ← items.mapM fun item => (·.1) <$> reify binders depth item
    return mkApp (mkConst ``Prog.ret) (← mkListLit (mkConst ``E) outs)
  if let some items := listItems? e then return ← ret items
  -- A call of another function may return a list: read its body here.
  match e.getAppFn with
  | .const name _ =>
    let known := name == ``choose || name == ``fadd || name == ``fmul || name == ``fneg || words.any (·.1 == name)
    if known || (← literal? e).isSome then ret [e] else reifyBody binders depth (← inline e)
  | _ => ret [e]

/-- The function `name` as a `Prog`, its parameters the calldata words. -/
def reifyFunction (name : Name) : MetaM Expr := do
  let some value := (← getConstInfo name).value? | throwError "{name} has no body"
  let mut (body, binders) : Expr × Binders := (value, #[])
  while body.isLambda do
    unless body.bindingDomain!.consumeMData.isConstOf ``Nat do
      throwError "parameter {binders.size} of {name} is not a number"
    binders := binders.push (mkApp (mkConst ``E.arg) (mkRawNatLit (4 + 32 * binders.size)), false)
    body := body.bindingBody!
  reifyBody binders 0 body

elab "reify% " f:ident : term => do
  reifyFunction (← realizeGlobalConstNoOverloadWithInfo f)

/-- `kernel_rfl name : ∀ xs, lhs = rhs`: the theorem, proved by `Eq.refl`
    and checked by Lean's kernel alone. The elaborator's own check of the
    same equation unfolds without sharing and does not end on a long body. -/
elab "kernel_rfl " n:ident " : " t:term : command => do
  let (type, value) ← liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    forallTelescope type fun xs body => do
      let some (α, lhs, _) := body.eq? | throwError "not an equation: {body}"
      return (type, ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α lhs))
  liftCoreM <| addDecl (.thmDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type, value })

/-- Declares what the module's header lists, for the function `f`. -/
elab "plain_kernel " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  let (arity, list) ← liftTermElabM do
    forallTelescope (← getConstInfo name).type fun xs result => do
      let result ← whnfR result
      unless result.isConstOf ``Nat || result.isAppOfArity ``List 1 do
        throwError "{name} returns neither a number nor a list of numbers"
      return (xs.size, !result.isConstOf ``Nat)
  let part (suffix : Name) : Ident := mkIdent (`_root_ ++ name ++ suffix)
  let (fn, cd) := (mkIdent (`_root_ ++ name), mkIdent `cd)
  let args ← (Array.range arity).mapM fun i => `(($cd $(quote (4 + 32 * i))))
  let call ← `($fn $args*)
  let value ← if list then pure call else `([$call])
  let (expr, link, kernel, ordered, denote) := (part `expr, part `link, part `kernel, part `ordered, part `denote)
  elabCommand (← `(set_option maxRecDepth 1000000 in def $expr : Adder.Prog := reify% $fn))
  elabCommand (← `(set_option maxRecDepth 1000000 in
    kernel_rfl $link : ∀ $cd : Adder.Calldata, Adder.Prog.den $cd $expr Adder.Trie.nil 0 = $value))
  elabCommand (← `(def $kernel : Adder.K (List Adder.V) := Adder.Prog.kernel $expr))
  elabCommand (← `(set_option maxRecDepth 1000000 in
    theorem $ordered : Adder.inOrder 0 (Adder.Prog.comp $expr Adder.Trie.nil 0 0).2 = true := by decide +kernel))
  elabCommand (← `(theorem $denote ($cd : Adder.Calldata) : Adder.denote $kernel $cd = $value :=
    (Adder.denote_plain $cd $expr $ordered).trans ($link $cd)))

end Adder.Read
