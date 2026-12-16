import Adder.Surface.Types

namespace Adder.Surface

/-- A read-only computation. Every step sees the same call and the first
    failure stops execution with its original revert data. -/
abbrev View (α : Type) := Call → May α

namespace View

instance : Monad View where
  pure x _ := pure x
  bind x k cd := x cd >>= fun a => k a cd

instance : MonadExceptOf (List Nat) View where
  throw e _ := throw e
  tryCatch x k cd := tryCatch (x cd) fun e => k e cd

-- Specialize the range before counting it. This keeps break and early
-- reverts in the same loop interpreter used for ordinary May programs.
instance (priority := high) : ForIn View Std.Legacy.Range Nat where
  forIn r s step cd := forIn (m := May) r s fun i a => step i a cd

variable {α β : Type}

theorem runBind (x : View α) (k : α → View β) (cd : Call) :
    (x >>= k) cd = (x cd >>= fun a => k a cd) := rfl

theorem runPure (x : α) (cd : Call) : (pure x : View α) cd = pure x := rfl

theorem runThrow (e : List Nat) (cd : Call) : (throw e : View α) cd = throw e := rfl

theorem runRange (r : Std.Legacy.Range) (s : α) (step : Nat → α → View (ForInStep α)) (cd : Call) :
    forIn r s step cd = forIn (m := May) r s (fun i a => step i a cd) := rfl

theorem runIf (p : Prop) [Decidable p] (x y : View α) (cd : Call) :
    (if p then x else y) cd = if p then x cd else y cd := by split <;> rfl

theorem runOption (x : Option α) (f : Option α → View β) (cd : Call) :
    f x cd = match x with
      | some a => f (some a) cd
      | none => f none cd := by cases x <;> rfl

end View
end Adder.Surface
