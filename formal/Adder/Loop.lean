/-
A loop whose number of turns is an input.

The body is a node list of its own. Its parameters below `size` are the state
carried from turn to turn; parameter `size` is the number of turns left, an
exact integer. The checker looks at the body once, from a state for the loop
head (the invariant) to the state the body leaves there, and `loop_sound`
carries that single check to every number of turns by induction.

What is here is the rule and its proof, with a small example in `LoopToy`.
The language cannot yet say "loop"; the meaning of one is written out as
`turns`.
-/
import Adder.Sound

namespace Adder

/-- The body's parameters when the state is `σ` and `r` turns are left. -/
def loopEnv (size : Nat) (σ : List Nat) (r : Nat) : Env :=
  fun j => if j = size then r else nth σ j

/-- One turn: the next state is the values of nodes `next` of the body. -/
def turn (cd : Calldata) (body : List Node) (next : List Nat) (size r : Nat) (σ : List Nat) : List Nat :=
  next.map (den cd (loopEnv size σ r) body)

/-- `r` turns, counting down to zero. -/
def turns (cd : Calldata) (body : List Node) (next : List Nat) (size : Nat) : Nat → List Nat → List Nat
  | 0, σ => σ
  | r + 1, σ => turns cd body next size r (turn cd body next size (r + 1) σ)

def all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && all2 p as bs
  | _, _ => false

theorem all2_rel {α β γ : Type} {p : α → β → Bool} {R : β → γ → Prop} {R' : α → γ → Prop}
    (hp : ∀ a b v, p a b = true → R b v → R' a v) :
    ∀ (as : List α) (bs : List β) (vs : List γ), all2 p as bs = true → Rel R bs vs → Rel R' as vs
  | [], [], [], _, _ => by simp [Rel]
  | [], [], _ :: _, _, h => by simp [Rel] at h
  | [], _ :: _, _, h, _ => by simp [all2] at h
  | _ :: _, [], _, h, _ => by simp [all2] at h
  | _ :: _, _ :: _, [], _, h => by simp [Rel] at h
  | a :: as, b :: bs, v :: vs, h, hr => by
      simp only [all2, Bool.and_eq_true] at h
      exact ⟨hp a b v h.1 hr.1, all2_rel hp as bs vs h.2 hr.2⟩

theorem nth_map (f : Nat → Nat) : ∀ (l : List Nat) (j o : Nat), nth? l j = some o → nth (l.map f) j = f o
  | [], _, _, h => by simp [nth?] at h
  | a :: _, 0, o, h => by
      have : a = o := by simpa [nth?] using h
      subst this
      rfl
  | _ :: l, j + 1, o, h => by
      have h' : nth? l j = some o := by simpa [nth?] using h
      simpa [nth] using nth_map f l j o h'

/-- An empty tagged memory says the same under any parameters. -/
theorem memOk_nil {cd : Calldata} {env env' : Env} {g g' : List Node} {mem : List (Nat × Nat)}
    (h : MemOk cd env g [] mem) : MemOk cd env' g' [] mem := by
  cases mem with
  | nil => simp [MemOk, Rel]
  | cons _ _ => simp [MemOk, Rel] at h

/-! ### From one turn to the next -/

/-- A slot of the loop-head state `f` against what the body leaves there, `b`:
    a state slot now holds the node that computes its next value, the counter
    slot holds one less, and a literal is unchanged. -/
def slotStep (c : Ctx) (next : List Nat) (size : Nat) (f b : Tag) : Bool :=
  match f, b with
  | .lit x, .lit y => x == y
  | .val vj bf, .val o bb =>
    match c.node vj with
    | some (.var j) => decide (j < size) && decide (nth? next j = some o) && decide (bb ≤ bf)
    | _ => false
  | .exact k, .pred k' => k == size && k' == size
  | _, _ => false

/-- The body's end state is the loop-head state, one turn later. -/
def stepOk (c : Ctx) (next : List Nat) (size : Nat) (head back : CState) : Bool :=
  decide (back.pc = head.pc) && all2 (slotStep c next size) head.tags back.tags &&
    decide (head.mem = []) && decide (back.mem = [])

theorem slotStep_sound {cd : Calldata} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} (f b : Tag) (v : Nat)
    (h : slotStep c next size f b = true) (hb : TagOk cd (loopEnv size σ (r + 1)) body b v) :
    TagOk cd (loopEnv size (turn cd body next size (r + 1) σ) r) body f v := by
  unfold slotStep at h
  split at h
  · rename_i x y
    have hv : v = y := hb
    have : x = y := by simpa using h
    subst this
    exact hv
  · rename_i vj bf o bb
    split at h
    · rename_i j hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hj, hnext⟩, hbound⟩ := h
      obtain ⟨hval, hle⟩ := hb
      refine ⟨?_, Nat.le_trans hle hbound⟩
      rw [den_var cd _ body (ctx_node hc hn)]
      have hne : j ≠ size := by omega
      simp only [loopEnv, hne, if_false, turn]
      rw [nth_map _ next j o hnext, ← hval, Nat.mod_mod]
    · cases h
  · rename_i k k'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := hb
    simp only [loopEnv, if_true] at h1 h2
    refine ⟨?_, by omega⟩
    simp only [loopEnv, if_true]
    omega
  · cases h

theorem step_transfer {cd : Calldata} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    {next : List Nat} {size r : Nat} {σ : List Nat} {head back : CState} {m : Machine}
    (h : stepOk c next size head back = true) (hb : StateOk cd (loopEnv size σ (r + 1)) body back m) :
    StateOk cd (loopEnv size (turn cd body next size (r + 1) σ) r) body head m := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hhead⟩, hback⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hb
  refine ⟨by rw [mpc, hpc], all2_rel (slotStep_sound hc) _ _ _ hslots mst, ?_⟩
  rw [hback] at mmem
  rw [hhead]
  exact memOk_nil mmem

/-- LOOP. Three checks of the body, each done once: the head forks on the
    counter, the taken side comes back to the head, and what it brings back is
    the head's state one turn later. Then from the head with `r` turns left
    the machine reaches the exit with the state `r` turns produce. -/
theorem loop_sound {cd : Calldata} {body : List Node} {c : Ctx} (hc : CtxOk body c)
    (hcd : ∀ o, cd o < W) {next : List Nat} {size nF nB : Nat} {head taken exit back : CState}
    {wF wB : List Nat}
    (hfork : forkOk c nF head size taken exit wF = true)
    (hbody : segOk c nB taken back wB = true)
    (hstep : stepOk c next size head back = true) {out : List Nat} :
    ∀ (r : Nat) (σ : List Nat) (m : Machine),
      StateOk cd (loopEnv size σ r) body head m →
      (∀ m', StateOk cd (loopEnv size (turns cd body next size r σ) 0) body exit m' →
        Reaches cd c.code m' out) →
      Reaches cd c.code m out
  | 0, σ, m, hm, k => by
      refine fork_sound hc hcd hfork hm (fun hne => ?_) (fun _ m' hm' => k m' hm')
      simp [loopEnv] at hne
  | r + 1, σ, m, hm, k => by
      refine fork_sound hc hcd hfork hm (fun _ m' hm' => ?_) (fun hz => ?_)
      · refine seg_sound hc hcd hbody hm' (fun m'' hm'' => ?_)
        exact loop_sound hc hcd hfork hbody hstep r _ m'' (step_transfer hc hstep hm'') k
      · simp [loopEnv] at hz

/-! ### Into the loop -/

/-- A slot of the state before the loop, `a`, against the loop-head state `f`:
    a state slot starts as the node `init` names, and the counter slot starts
    as the calldata word at `count`. `cg` is the context before the loop. -/
def slotEntry (cg c : Ctx) (init : List Nat) (size count : Nat) (f a : Tag) : Bool :=
  match f with
  | .lit x =>
    match a with
    | .lit y => x == y
    | _ => false
  | .val vj bf =>
    match c.node vj with
    | some (.var j) =>
      match nth? init j with
      | some x => decide (j < size) && tagIs cg a x && decide (bnd a ≤ bf)
      | none => false
    | _ => false
  | .exact k =>
    match a with
    | .word o => k == size && o == count
    | _ => false
  | _ => false

def entryOk (cg c : Ctx) (init : List Nat) (size count : Nat) (before head : CState) : Bool :=
  decide (head.pc = before.pc) && all2 (slotEntry cg c init size count) head.tags before.tags &&
    decide (head.mem = []) && decide (before.mem = [])

theorem slotEntry_sound {cd : Calldata} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) (hcd : ∀ o, cd o < W)
    {init : List Nat} {size count : Nat} (f a : Tag) (v : Nat)
    (h : slotEntry cg c init size count f a = true) (ha : TagOk cd env g a v) :
    TagOk cd (loopEnv size (init.map (den cd env g)) (cd count)) body f v := by
  unfold slotEntry at h
  split at h
  · rename_i x
    split at h
    · rename_i y
      have hv : v = y := ha
      have : x = y := by simpa using h
      subst this
      exact hv
    · cases h
  · rename_i vj bf
    split at h
    · rename_i j hn
      split at h
      · rename_i x hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hj, hx'⟩, hbound⟩ := h
        obtain ⟨hval, hle⟩ := tagIs_sound hg hcd ha hx'
        refine ⟨?_, Nat.le_trans hle hbound⟩
        rw [den_var cd _ body (ctx_node hc hn)]
        have hne : j ≠ size := by omega
        simp only [loopEnv, hne, if_false]
        rw [nth_map _ init j x hx, ← hval, Nat.mod_mod]
      · cases h
    · cases h
  · rename_i k
    split at h
    · rename_i o
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hv : v = cd o := ha
      show v = loopEnv k _ (cd o) k ∧ v < W
      simp only [loopEnv, if_true]
      exact ⟨hv, by rw [hv]; exact hcd o⟩
    · cases h
  · cases h

/-- ENTRY. The state before the loop is the loop-head state for the initial
    values, with as many turns left as the calldata word at `count` says. -/
theorem entry_transfer {cd : Calldata} {env : Env} {g body : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk body c) (hcd : ∀ o, cd o < W)
    {init : List Nat} {size count : Nat} {before head : CState} {m : Machine}
    (h : entryOk cg c init size count before head = true) (hm : StateOk cd env g before m) :
    StateOk cd (loopEnv size (init.map (den cd env g)) (cd count)) body head m := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpc, hslots⟩, hhead⟩, hbefore⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotEntry_sound hg hc hcd) _ _ _ hslots mst, ?_⟩
  rw [hbefore] at mmem
  rw [hhead]
  exact memOk_nil mmem

end Adder
