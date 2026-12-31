/- Checked operations for Lean's own do elaborator. The syntax
   check only reports errors. No loop, binding or condition is rewritten. -/
import Tarn.Surface.Helpers
import Tarn.Surface.Checked

namespace Tarn.Surface.Forward.Math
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
end Tarn.Surface.Forward.Math

namespace Tarn.Surface

/-- Give checked writes a field name without changing Lean's Array.set. -/
abbrev MemArray (α : Type) := Array α

def MemArray.set (xs : MemArray α) (i : Nat) (v : α) : May (MemArray α) :=
  Checked.set xs i v

namespace StdDo

/-- Keep the expected monad semireducible. Unfolding Pure to a function
    too early loses monadic lifts and legacy forIn inference in Lean 4.36. -/
def Action (α : Type) := Pure α

def run (x : Action α) : Pure α := x

instance : Monad Action where
  pure x := Core.ret (m := Pure) x
  bind x k := Core.seq (m := Pure) x k

instance : MonadExceptOf (List Nat) Action where
  throw e := Core.fail (m := Pure) e
  tryCatch x k := tryCatch (m := Pure) x k

instance : MonadTarn Action where
  turns f n s := MonadTarn.turns (m := Pure) f n s
  readCall f := MonadTarn.readCall (m := Pure) f

instance : MonadLift May Action where
  monadLift x := Core.call (m := Pure) x

instance : MonadLift Pure Action where
  monadLift x := x

def finish {σ τ : Type} (pack : σ → τ) (x : Pure (ForInStep σ)) : Pure (Core.LoopStep τ) :=
  Core.seq x fun t => Core.ret (match t with
    | .done s => .brk (pack s)
    | .yield s => .cont (pack s))

instance range : ForIn Action Std.Legacy.Range Nat where
  forIn r init f := Core.forLoop (m := Pure) r.size init fun i s =>
    finish id (run (f (r.start + i * r.step) s))

-- No Inhabited premise. Otherwise polymorphic code could silently fall
-- back to Lean's pure instance. Fin indices inherit the Nat instance.
scoped instance (priority := high) readArray :
    GetElem (Array α) Nat (May α) (fun _ _ => True) where
  getElem xs i _ :=
    if h : i < xs.size then .ok xs[i] else .error (panicPayload 0x32)

scoped instance (priority := high) readUSize :
    GetElem (Array α) USize (May α) (fun _ _ => True) where
  getElem xs i _ := xs[i.toNat]

section
variable {α : Type} [Checked.Arithmetic α] {m : Type → Type} [Monad m] [MonadLiftT May m]

-- Default instances are global in Lean. Require a scoped witness so
-- outside standard Tarn blocks the fallback is never applicable.
class Enabled : Prop where
  active : True

scoped instance : Enabled := ⟨trivial⟩

-- A numeral in an action can be defaulted to Nat before Lean inserts
-- liftM. Prefer the ordinary May instances for intermediate expressions.
@[default_instance 105] scoped instance (priority := 950) [Enabled] : HAdd α α (Action α) :=
  ⟨fun a b => liftM (Checked.Arithmetic.add a b)⟩
@[default_instance 105] scoped instance (priority := 950) [Enabled] : HSub α α (Action α) :=
  ⟨fun a b => liftM (Checked.Arithmetic.sub a b)⟩
@[default_instance 105] scoped instance (priority := 950) [Enabled] : HMul α α (Action α) :=
  ⟨fun a b => liftM (Checked.Arithmetic.mul a b)⟩
@[default_instance 105] scoped instance (priority := 950) [Enabled] : HDiv α α (Action α) :=
  ⟨fun a b => liftM (Checked.Arithmetic.div a b)⟩
@[default_instance 105] scoped instance (priority := 950) [Enabled] : HMod α α (Action α) :=
  ⟨fun a b => liftM (Checked.Arithmetic.mod a b)⟩

scoped instance : HAdd (m α) α (m α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.add a y⟩
scoped instance : HAdd α (m α) (m α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.add x b⟩
scoped instance : HAdd (m α) (m α) (m α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => liftM (Checked.Arithmetic.add a b)⟩

scoped instance : HSub (m α) α (m α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.sub a y⟩
scoped instance : HSub α (m α) (m α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.sub x b⟩
scoped instance : HSub (m α) (m α) (m α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => liftM (Checked.Arithmetic.sub a b)⟩

scoped instance : HMul (m α) α (m α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.mul a y⟩
scoped instance : HMul α (m α) (m α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.mul x b⟩
scoped instance : HMul (m α) (m α) (m α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => liftM (Checked.Arithmetic.mul a b)⟩

scoped instance : HDiv (m α) α (m α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.div a y⟩
scoped instance : HDiv α (m α) (m α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.div x b⟩
scoped instance : HDiv (m α) (m α) (m α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => liftM (Checked.Arithmetic.div a b)⟩

scoped instance : HMod (m α) α (m α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.mod a y⟩
scoped instance : HMod α (m α) (m α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.mod x b⟩
scoped instance : HMod (m α) (m α) (m α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => liftM (Checked.Arithmetic.mod a b)⟩
end

/- Low-level kernels take the call explicitly. Keep their range instances
    separate from checked arithmetic and memory reads. -/
namespace Explicit

def index (r : Std.Legacy.Range) (remaining : Nat) :=
  -- For unit strides use the countdown directly, as in kernel_do.
  if r.step = 1 then r.stop - min remaining r.size
  else r.start + (r.size - min remaining r.size) * r.step

scoped instance (priority := high) rangeMay : ForIn May Std.Legacy.Range Nat where
  forIn r s f := Core.rangeMay r.size s fun i => f (index r i)

scoped instance (priority := high) rangeId : ForIn Id Std.Legacy.Range Nat where
  forIn r s f := Core.rangePure r.size s fun i => f (index r i)

end Explicit

-- Resolve the pure instance here, outside the scope of readArray.
end StdDo

def StdDo.uncheckedRead [Inhabited α] (xs : Array α) (i : Nat) := xs[i]!

namespace StdDo
open Lean Parser.Term

def store? (s : Syntax) : Option (Ident × Term × Term) := do
  if s.isOfKind `Tarn.Prelude.arrayWrite then return (⟨s[0]⟩, ⟨s[3]⟩, ⟨s[6]⟩)
  _root_.guard (s.isOfKind ``doReassign)
  let lhs := s[0][0]
  _root_.guard (lhs[0].isIdent && lhs[1].getAtomVal == "[")
  return (⟨lhs[0]⟩, ⟨lhs[2]⟩, ⟨s[0][4]⟩)

private def isUnchecked (s : Syntax) : Bool :=
  s[0].getAtomVal == "unchecked" && s[1].getAtomVal == "do"

private def shortCircuit (s : Syntax) : Bool :=
  s.getNumArgs == 3 && ["&&", "||"].contains s[1].getAtomVal

private def shortMessage :=
  "Tarn: effects inside && or || can change evaluation order, use an explicit if"

-- These checks need types. Return the elaborated expression unchanged.
open Elab Term Meta in
elab "std_alias% " t:term:arg : term <= expected => do
  let e ← elabTerm t expected
  let ty ← withReducible <| whnf (← instantiateMVars (← inferType e))
  if ty.isAppOf ``Array && e.consumeMData.isFVar then
    throwErrorAt t "tarn_do: non-linear array alias, use indexing or update the original array"
  return e

-- Unfold type abbreviations too. A Pure reduces to Call → May α.
open Meta in
def isAction (type : Expr) : MetaM Bool := withReducible do
  let ty ← whnf type
  if ty.isForall && ty.bindingDomain!.isConstOf ``Call then
    return (← whnf ty.bindingBody!).isAppOf ``Except
  return ty.isAppOf ``Action || ty.isAppOf ``Except || Surface.Forward.registeredAction (← getEnv) ty

open Elab Term Meta in
elab "std_scalar% " t:term:arg : term => do
  let e ← elabTerm t none
  let ty ← instantiateMVars (← inferType e)
  if ← isAction ty then
    throwErrorAt t shortMessage
  return e

def discardMessage :=
  "Tarn: discarding an array element does not run its action, bind it first and run it explicitly"

open Elab Term Meta in
elab "std_discard% " t:term:arg : term => do
  let e ← elabTerm t none
  let ty ← instantiateMVars (← inferType e)
  if ty.isAppOf ``May then
    if ← isAction ty.appArg! then throwErrorAt t discardMessage
  return e

private partial def lint (s : Syntax) (raw := false) (kernel := false)
    (loop := false) (short := false) (bound := false) : MacroM Unit := do
  if short && (s.isOfKind ``nestedAction || s[0].getAtomVal == "checked!") then
    Macro.throwErrorAt s shortMessage
  if !kernel && loop && s.isOfKind ``doReturn then
    Macro.throwErrorAt s "tarn_do: return inside a loop is unsupported, use break"
  if !kernel && s.isOfKind ``doLetArrow then
    let d := s[3]
    if d[4].getNumArgs != 0 && !(d[0].isOfKind ``app && d[0][0].getId == `some) then
      Macro.throwErrorAt d[4][0] "tarn_do: only a 'let some' binding supports a fallback after |"
  if !raw && s[0].getAtomVal == "-" then
    Macro.throwErrorAt s "Tarn: checked unary minus requires an explicit bind, use ← Checked.Arithmetic.sub 0 x"
  if (store? s).isSome then
    let some (_,i,v) := store? s | unreachable!
    lint i raw kernel loop short
    lint v raw kernel loop short
    return
  if !raw && s.isOfKind ``«term__[_]» && !bound then
    Macro.throwErrorAt s "Tarn: checked indexing requires an explicit bind, use let x ← xs[i]"
  if s.isOfKind ``doWhile || s.isOfKind ``doRepeat || s.isOfKind ``doRepeatUntil then
    Macro.throwErrorAt s[0] "Tarn: unbounded loops are unsupported, use a bounded for loop"
  if s.isOfKind ``doTry then
    Macro.throwErrorAt s[0] "Tarn: try is unsupported, reverts must propagate"
  if !raw then
    if s.isOfKind ``«term__[_]_!» then
      Macro.throwErrorAt s "Tarn: panicking indexing is unsupported, use let x ← xs[i]"
    if s.isOfKind `Tarn.Prelude.arrayRead then
      Macro.throwErrorAt s "Tarn: close the low-level Tarn.Prelude scope to use checked indexing"
  let arrow := s.isOfKind ``doLetArrow || s.isOfKind ``doReassignArrow
  if arrow then
    let d := if s.isOfKind ``doLetArrow then s[3] else s[0]
    lint d[3] raw kernel loop short true
    lint d[4] raw kernel loop short
    return
  if shortCircuit s then
    lint s[0] raw kernel loop short
    lint s[2] raw kernel loop true
    return
  let bind := s.isOfKind ``nestedAction || (bound &&
    (s.isOfKind ``doExpr || s.isOfKind ``paren || s.isOfKind ``typeAscription))
  for arg in s.getArgs do lint arg (raw || isUnchecked s) kernel (loop || s.isOfKind ``doFor) short bind

-- Array assignment is Tarn notation. Use set! only in an explicit
-- unchecked scope. Leave control, assignments and binding identity to Lean.
private partial def accesses (s : Syntax) (raw := false) (wrap := false)
    (short := false) (discarded := false) : MacroM Syntax := withRef s do
  if (!raw || wrap) && s.isOfKind ``doLet && s[1].getNumArgs == 0 then
    let d := s[3][0]
    if d[4].isIdent || d[4].isOfKind ``paren || d[4].isOfKind ``typeAscription then
      let value : Term := ⟨← accesses d[4] raw wrap short⟩
      let rhs ← `(std_alias% $value)
      return s.setArg 3 (s[3].setArg 0 (d.setArg 4 rhs))
  if !raw && s.isOfKind ``«term__[_]» then
    -- Constrain the result before do elaboration can request Action α
    -- directly (especially for a let-bound rather than mutable array).
    let t : Term := ⟨s⟩
    if discarded then return (← `(std_discard% $t)).raw
    return (← `(($t : May _))).raw
  if s.isOfKind ``doLetArrow || s.isOfKind ``doReassignArrow then
    -- An arrow RHS is parsed as a doElem too. Keep an unchecked term
    -- parenthesized so its return is local even in Lean's legacy do.
    let pos := if s.isOfKind ``doLetArrow then 3 else 0
    let rhs := s[pos][3]
    if rhs.isOfKind ``doExpr && isUnchecked rhs[0] then
      let t : Term := ⟨rhs[0]⟩
      let rhs ← `(doElem| ($t))
      return ← accesses (s.setArg pos (s[pos].setArg 3 rhs)) raw wrap
  if s.isOfKind ``doExpr && isUnchecked s[0] then
    -- A do element shares the enclosing mutable context, unlike a term.
    let body : DoSeq := ⟨← accesses s[0][2] true true⟩
    return (← `(doElem| do $body)).raw
  if let some (a,i,v) := store? s then
    let j : Term := ⟨← accesses i raw wrap⟩
    let x : Term := ⟨← accesses v raw wrap⟩
    if raw then return (← `(doElem| $a:ident := Array.set! $a $j $x)).raw
    return (← `(doElem| $a:ident ← MemArray.set $a $j $x)).raw
  if raw then
    if s[0].getAtomVal == "returnWords!" then
      if let some t ← Macro.expandMacro? s then return ← accesses t true wrap
    if s.isOfKind `Tarn.Prelude.arrayRead || s.isOfKind ``«term__[_]» || s.isOfKind ``«term__[_]_!» then
      let a : Term := ⟨← accesses s[0] true wrap⟩
      let i : Term := ⟨← accesses s[if s.isOfKind ``«term__[_]» then 2 else 3] true wrap⟩
      if wrap then return (← `(uncheckedRead $a $i)).raw
      return (← `(getElem! $a $i)).raw
  let discardRead := !raw && ((discarded && !s.isOfKind ``nestedAction) || (s.isOfKind ``doLetArrow && s[3][0].isOfKind ``hole))
  let isShort := shortCircuit s
  let mut args := Array.mkEmpty s.getNumArgs
  for i in [:s.getNumArgs] do
    args := args.push (← accesses s[i] (raw || isUnchecked s) (wrap || isUnchecked s)
      (short || (isShort && i == 2)) discardRead)
  let result := s.setArgs args
  if short && !raw && s.getKind.getPrefix.isAnonymous && ["+", "-", "*", "/", "%"].contains s[1].getAtomVal then
    let t : Term := ⟨result⟩
    return (← `(std_scalar% $t)).raw
  if wrap && s.getKind.getPrefix.isAnonymous &&
      (["+", "-", "*", "/", "%"].contains s[1].getAtomVal || s[0].getAtomVal == "-") then
    let t : Term := ⟨result⟩
    return (← `(term| open scoped Tarn.Surface.Unchecked in $t)).raw
  return result

def wrappingNatInstances : List Name :=
  [``Surface.Pure.instAddNat, ``Surface.Pure.instSubNat, ``Surface.Pure.instMulNat, ``Surface.Pure.instDivNat, ``Surface.Pure.instModNat,
   ``Surface.Pure.instAndOpNat, ``Surface.Pure.instOrOpNat, ``Surface.Pure.instXorOpNat, ``Surface.Pure.instShiftLeftNat,
   ``Surface.Pure.instShiftRightNat]

-- Resolve delayed numeral constraints while the scoped instances are active.
elab "std_action% " t:term:arg : term <= expected => do
  let saved := Meta.instanceExtension.getState (← getEnv)
  let math := wrappingNatInstances.foldl Meta.Instances.eraseCore saved
  modifyEnv fun e => Meta.instanceExtension.modifyState e (fun _ => math)
  Meta.resetSynthInstanceCache
  try
    Elab.Term.elabTermAndSynthesize t expected
  finally
    modifyEnv fun e => Meta.instanceExtension.modifyState e (fun _ => saved)
    Meta.resetSynthInstanceCache

macro "std_view% " body:doSeq : term => do
  lint body
  let body : DoSeq := ⟨← accesses body⟩
  `(open scoped Tarn.Surface.StdDo Tarn.Surface.Forward.Math in std_action% (run (do $body)))

macro "std_tx% " body:doSeq : term => do
  lint body
  let body : DoSeq := ⟨← accesses body⟩
  `(open scoped Tarn.Surface.Forward.Math in std_action% (do $body))

macro:max "std_kernel% " body:doSeq : term => do
  lint body true true
  let body : DoSeq := ⟨← accesses body true⟩
  `(open scoped Tarn.Surface.StdDo.Explicit in do $body)

end StdDo
end Tarn.Surface
