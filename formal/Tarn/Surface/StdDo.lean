/- Opt-in checked operations for Lean's own do elaborator. The syntax
   check only reports errors. No loop, binding or condition is rewritten. -/
import Tarn.Core

namespace Tarn.Surface

/-- Give checked writes a field name without changing Lean's Array.set. -/
abbrev MemArray (α : Type) := Array α

def MemArray.set (xs : MemArray α) (i : Nat) (v : α) : May (MemArray α) :=
  Checked.set xs i v

namespace StdDo

/-- Keep the expected monad semireducible. Unfolding View to a function
    too early loses monadic lifts and legacy forIn inference in Lean 4.36. -/
def Action (α : Type) := View α

def run (x : Action α) : View α := x

instance : Monad Action where
  pure x := Core.ret (m := View) x
  bind x k := Core.seq (m := View) x k

instance : MonadExceptOf (List Nat) Action where
  throw e := Core.fail (m := View) e
  tryCatch x k := tryCatch (m := View) x k

instance : MonadLift May Action where
  monadLift x := Core.call (m := View) x

instance : MonadLift View Action where
  monadLift x := x

def finish {σ τ : Type} (pack : σ → τ) (x : View (ForInStep σ)) : View (Core.LoopStep τ) :=
  Core.seq x fun t => Core.ret (match t with
    | .done s => .brk (pack s)
    | .yield s => .cont (pack s))

instance range : ForIn Action Std.Legacy.Range Nat where
  forIn r init f := Core.forLoop (m := View) r.size init fun i s =>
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
variable {α : Type} [Checked.Arithmetic α]

scoped instance : HAdd (May α) α (May α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.add a y⟩
scoped instance : HAdd α (May α) (May α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.add x b⟩
scoped instance : HAdd (May α) (May α) (May α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => Checked.Arithmetic.add a b⟩

scoped instance : HSub (May α) α (May α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.sub a y⟩
scoped instance : HSub α (May α) (May α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.sub x b⟩
scoped instance : HSub (May α) (May α) (May α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => Checked.Arithmetic.sub a b⟩

scoped instance : HMul (May α) α (May α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.mul a y⟩
scoped instance : HMul α (May α) (May α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.mul x b⟩
scoped instance : HMul (May α) (May α) (May α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => Checked.Arithmetic.mul a b⟩

scoped instance : HDiv (May α) α (May α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.div a y⟩
scoped instance : HDiv α (May α) (May α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.div x b⟩
scoped instance : HDiv (May α) (May α) (May α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => Checked.Arithmetic.div a b⟩

scoped instance : HMod (May α) α (May α) :=
  ⟨fun x y => x >>= fun a => Checked.Arithmetic.mod a y⟩
scoped instance : HMod α (May α) (May α) :=
  ⟨fun x y => y >>= fun b => Checked.Arithmetic.mod x b⟩
scoped instance : HMod (May α) (May α) (May α) :=
  ⟨fun x y => x >>= fun a => y >>= fun b => Checked.Arithmetic.mod a b⟩
end

open Lean Parser.Term

private partial def lint (s : Syntax) : MacroM Unit := do
  if s.isOfKind ``doWhile || s.isOfKind ``doRepeat || s.isOfKind ``doRepeatUntil then
    Macro.throwErrorAt s[0] "Tarn: unbounded loops are unsupported, use a bounded for loop"
  if s.isOfKind ``doTry then
    Macro.throwErrorAt s[0] "Tarn: try is unsupported, reverts must propagate"
  if s.isOfKind ``«term__[_]_!» then
    Macro.throwErrorAt s "Tarn: panicking indexing is unsupported, use let x ← xs[i]"
  if s.isOfKind `Tarn.Prelude.arrayWrite ||
      (s.isOfKind ``doReassign && s[0][0].isOfKind ``«term__[_]») then
    Macro.throwErrorAt s "Tarn: use xs ← xs.set i v with a MemArray for a checked write"
  if s.isOfKind `Tarn.Prelude.arrayRead then
    Macro.throwErrorAt s "Tarn: close the low-level Tarn.Prelude scope to use checked indexing"
  for arg in s.getArgs do lint arg

/-- Lint the source and give the unmodified do sequence its expected monad. -/
macro "tarn_do_std " body:doSeq : term => do
  lint body
  `(open scoped Tarn.Surface.StdDo in run (do $body))

end StdDo
end Tarn.Surface
