/-
Rules for a contract of several functions. Its code starts with a dispatcher:
it takes the selector from the first calldata word, compares it with each
function's in turn, jumps to the one that matches and reverts if none does.

The dispatcher is checked like any code, against a node list of its own: the
first word, the number 224, that word shifted down by it to its four top
bytes, and for each function a number and a comparison. `selector_hit` and `selector_miss` read
the branch on a comparison as a fact about the call's selector, the
`dispatch_` rules read `dispatch` under those facts, and `empty_transfer`
hands the machine over to the function's own check, which starts from an
empty stack.
-/
import Adder.Proof.Build
import Adder.Proof.Loop

namespace Adder.Kernel

variable {μ : Nat}

theorem dispatch_skip {sel : Nat} {k : K (List V)} {rest : Contract} {cd : Call} (h : selector cd ≠ sel) :
    dispatch ((sel, k) :: rest) cd = dispatch rest cd := by
  simp [dispatch, h]

theorem dispatch_hit {sel : Nat} {k : K (List V)} {rest : Contract} {cd : Call} (h : selector cd = sel) :
    dispatch ((sel, k) :: rest) cd = outcome k cd := by
  simp [dispatch, h]

theorem dispatch_none (cd : Call) : dispatch [] cd = .reverts [] := rfl

/-- Node `r` of a dispatcher's list is 1 where the call's selector is `s`:
    node 0 is the first word, node 2 its top four bytes (shifted right by
    node 1, the number 224), and node `n` is `s`. -/
theorem selector_test (μ : Nat) (cd : Call) (L : Loops) (env : Env) {g : List Node} {r n s : Nat}
    (h0 : nodeAt g 0 = some (.word 0)) (h1 : nodeAt g 1 = some (.num 224))
    (h2 : nodeAt g 2 = some (.op .shr [1, 0])) (hn : nodeAt g n = some (.num s))
    (hr : nodeAt g r = some (.op .eq [n, 2])) (h2r : 2 < r) (hnr : n < r) :
    den μ cd L env g r = if selector cd = s then 1 else 0 := by
  have e2 : den μ cd L env g 2 = selector cd := by
    rw [den_op μ cd L env g h2 ⟨by decide, by decide, trivial⟩]
    simp [Op.eval, den_num μ cd L env g h1, den_word μ cd L env g h0, selector]
  rw [den_op μ cd L env g hr ⟨hnr, h2r, trivial⟩]
  simp only [List.map]
  rw [den_num μ cd L env g hn, e2]
  show (if s = selector cd then 1 else 0) = _
  by_cases h : selector cd = s
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]

/-- The branch taken on a dispatcher's comparison: the call has that selector. -/
theorem selector_hit {cd : Call} {L : Loops} {env : Env} {g : List Node} {r n s : Nat}
    (h0 : nodeAt g 0 = some (.word 0)) (h1 : nodeAt g 1 = some (.num 224))
    (h2 : nodeAt g 2 = some (.op .shr [1, 0])) (hn : nodeAt g n = some (.num s))
    (hr : nodeAt g r = some (.op .eq [n, 2])) (h2r : 2 < r) (hnr : n < r)
    (c : Chosen (den μ cd L env g r) true) : selector cd = s := by
  rw [selector_test μ cd L env h0 h1 h2 hn hr h2r hnr] at c
  by_cases h : selector cd = s
  · exact h
  · simp [Chosen, h] at c

/-- The branch not taken: the call has another selector. -/
theorem selector_miss {cd : Call} {L : Loops} {env : Env} {g : List Node} {r n s : Nat}
    (h0 : nodeAt g 0 = some (.word 0)) (h1 : nodeAt g 1 = some (.num 224))
    (h2 : nodeAt g 2 = some (.op .shr [1, 0])) (hn : nodeAt g n = some (.num s))
    (hr : nodeAt g r = some (.op .eq [n, 2])) (h2r : 2 < r) (hnr : n < r)
    (c : Chosen (den μ cd L env g r) false) : selector cd ≠ s := by
  rw [selector_test μ cd L env h0 h1 h2 hn hr h2r hnr] at c
  intro h
  simp [Chosen, h] at c

/-- A state with nothing on the stack and nothing in memory says the same
    about any kernel, of any modulus: where the dispatcher's check ends, a
    function's starts, and each function has its own modulus. -/
theorem empty_transfer {cd : Call} {L L' : Loops} {env env' : Env} {g g' : List Node} {pc : Nat}
    {m : Machine} {μ' : Nat} (h : StateOk μ cd L env g ⟨pc, [], []⟩ m) : StateOk μ' cd L' env' g' ⟨pc, [], []⟩ m := by
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := h
  refine ⟨hpc, ?_, memOk_nil hmem⟩
  cases st with
  | nil => simp [Rel]
  | cons _ _ => simp [Rel] at hst

end Adder.Kernel

/-- info: 'Adder.Kernel.selector_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.selector_hit

/-- info: 'Adder.Kernel.empty_transfer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Adder.Kernel.empty_transfer
