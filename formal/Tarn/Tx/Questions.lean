/- The congruence rules of `Normalize` for the other questions with operands:
   `simp` rewrites the operands of an `ask` and its continuation together.
   `Normalize` is part of what an audit pins and the compiler loads it, so
   these stand here, for proofs about a source alone. GAS needs no rule: it has
   no operand, and `Test/Tx/Questions.lean` holds `simp` to that. -/
import Tarn.Tx.Normalize

namespace Tarn.Tx

variable {α : Type}

@[congr] theorem ask_callcode_congr {a a' v v' g g' : Nat} {i i' : List Nat} {s s' : Own}
    {k k' : Reply → RunWith α} (ha : a = a') (hv : v = v') (hg : g = g') (hi : i = i')
    (hs : s = s') (hk : ∀ r, k r = k' r) :
    RunWith.ask (.callcode a v g i) s k = .ask (.callcode a' v' g' i') s' k' := by
  subst_vars; rw [funext hk]

@[congr] theorem ask_delegate_congr {a a' g g' : Nat} {i i' : List Nat} {s s' : Own}
    {k k' : Reply → RunWith α} (ha : a = a') (hg : g = g') (hi : i = i')
    (hs : s = s') (hk : ∀ r, k r = k' r) :
    RunWith.ask (.delegate a g i) s k = .ask (.delegate a' g' i') s' k' := by
  subst_vars; rw [funext hk]

@[congr] theorem ask_balance_congr {a a' : Nat} {s s' : Own} {k k' : Nat → RunWith α}
    (ha : a = a') (hs : s = s') (hk : ∀ n, k n = k' n) :
    RunWith.ask (.balance a) s k = .ask (.balance a') s' k' := by
  subst_vars; rw [funext hk]

@[congr] theorem ask_codeSize_congr {a a' : Nat} {s s' : Own} {k k' : Nat → RunWith α}
    (ha : a = a') (hs : s = s') (hk : ∀ n, k n = k' n) :
    RunWith.ask (.codeSize a) s k = .ask (.codeSize a') s' k' := by
  subst_vars; rw [funext hk]

@[congr] theorem ask_codeHash_congr {a a' : Nat} {s s' : Own} {k k' : Nat → RunWith α}
    (ha : a = a') (hs : s = s') (hk : ∀ n, k n = k' n) :
    RunWith.ask (.codeHash a) s k = .ask (.codeHash a') s' k' := by
  subst_vars; rw [funext hk]

@[congr] theorem ask_code_congr {a a' : Nat} {s s' : Own} {k k' : List Nat → RunWith α}
    (ha : a = a') (hs : s = s') (hk : ∀ d, k d = k' d) :
    RunWith.ask (.code a) s k = .ask (.code a') s' k' := by
  subst_vars; rw [funext hk]

end Tarn.Tx
