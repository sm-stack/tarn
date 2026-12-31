/-
A map from positions to values that Lean's kernel reads in logarithmic time.
The checker never builds one: it is handed a literal and checks it against the
list it stands for, so no property of insertion is needed.
-/
import Tarn.Lang

namespace Tarn

inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (l r : Trie α)

namespace Trie

/-- Position 0 is at the root; odd positions continue left, even ones right.
    Written with `Nat.beq` and `cond`, which the kernel evaluates directly. -/
def get {α : Type} : Trie α → Nat → Option α
  | nil, _ => none
  | node v l r, i => cond (Nat.beq i 0) v (cond (Nat.beq (i % 2) 1) (get l (i / 2)) (get r (i / 2 - 1)))

/-- The trie holds `l` at positions `i`, `i + 1`, ... -/
def holds {α : Type} [DecidableEq α] (t : Trie α) : List α → Nat → Bool
  | [], _ => true
  | a :: l, i => decide (t.get i = some a) && holds t l (i + 1)

end Trie

end Tarn
