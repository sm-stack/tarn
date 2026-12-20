import Tarn.Surface.Types

namespace Tarn.Surface

/-- A read-only computation. Every step sees the same call and the first
    failure stops execution with its original revert data. -/
abbrev Pure (α : Type) := Call → May α

namespace Pure

instance : Monad Pure where
  pure x _ := pure x
  bind x k cd := x cd >>= fun a => k a cd

instance : MonadExceptOf (List Nat) Pure where
  throw e _ := throw e
  tryCatch x k cd := tryCatch (x cd) fun e => k e cd

variable {α β : Type}

theorem runBind (x : Pure α) (k : α → Pure β) (cd : Call) :
    (x >>= k) cd = (x cd >>= fun a => k a cd) := rfl

theorem runPure (x : α) (cd : Call) : (pure x : Pure α) cd = pure x := rfl

theorem runThrow (e : List Nat) (cd : Call) : (throw e : Pure α) cd = throw e := rfl

theorem runIf (p : Prop) [Decidable p] (x y : Pure α) (cd : Call) :
    (if p then x else y) cd = if p then x cd else y cd := by split <;> rfl

theorem runOption (x : Option α) (f : Option α → Pure β) (cd : Call) :
    f x cd = match x with
      | some a => f (some a) cd
      | none => f none cd := by cases x <;> rfl

end Pure
end Tarn.Surface
