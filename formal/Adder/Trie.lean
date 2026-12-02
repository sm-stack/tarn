/-
A map from positions to values that Lean's kernel reads in logarithmic time.
The checker never builds one: it is handed a literal and checks it against the
list it stands for, so no property of insertion is needed.
-/
import Adder.Lang

namespace Adder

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

/-- `t` is the node list `g`, which has `n` nodes. -/
def graphOk (g : List Node) (t : Trie Node) (n : Nat) : Bool :=
  t.holds g 0 && decide (g.length = n)

theorem holds_get {t : Trie Node} :
    ∀ (l : List Node) (i j : Nat) (nd : Node), t.holds l i = true → nodeAt l j = some nd → t.get (i + j) = some nd
  | [], _, _, _, _, h => by simp [nodeAt] at h
  | a :: l, i, 0, nd, hh, h => by
      have ha : a = nd := by simpa [nodeAt] using h
      subst ha
      simp only [Trie.holds, Bool.and_eq_true, decide_eq_true_eq] at hh
      simpa using hh.1
  | a :: l, i, j + 1, nd, hh, h => by
      have h' : nodeAt l j = some nd := by simpa [nodeAt] using h
      simp only [Trie.holds, Bool.and_eq_true] at hh
      have := holds_get l (i + 1) j nd hh.2 h'
      have e : i + 1 + j = i + (j + 1) := by omega
      rw [e] at this
      exact this

theorem nodeAt_lt : ∀ (l : List Node) (j : Nat), j < l.length → ∃ nd, nodeAt l j = some nd
  | [], _, h => by simp at h
  | a :: _, 0, _ => ⟨a, rfl⟩
  | _ :: l, j + 1, h => by
      have h' : j < l.length := by simpa using h
      obtain ⟨nd, hn⟩ := nodeAt_lt l j h'
      exact ⟨nd, by simpa [nodeAt] using hn⟩

/-- Reading a checked trie below its length gives the node at that position. -/
theorem graph_node {g : List Node} {t : Trie Node} {n r : Nat} {nd : Node}
    (h : graphOk g t n = true) (hr : r < n) (hg : t.get r = some nd) : nodeAt g r = some nd := by
  simp only [graphOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hh, hlen⟩ := h
  subst hlen
  obtain ⟨x, hx⟩ := nodeAt_lt g r hr
  have := holds_get g 0 r x hh hx
  rw [Nat.zero_add, hg] at this
  cases this
  exact hx

end Adder
