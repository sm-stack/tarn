/- The simp sets of `Rules` and `Frame`. An attribute can be used only in a
   later module than the one that registers it. -/
import Lean.Meta.Tactic.Simp.RegisterCommand

/-- Weakest preconditions of `Tx` actions, one rule for each. -/
register_simp_attr tx_wp

/-- What a state and a packed word read after writes. -/
register_simp_attr tx_frame

/-- Inequalities of slots, read off `[k₁, k₂, …].Pairwise (· ≠ ·)`. -/
register_simp_attr tx_apart
