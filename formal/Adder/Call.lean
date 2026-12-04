/-
The rule for a call of a function of the kernel.

A function is a body of the kernel, and its code is laid out once. A call
puts the arguments and a return address on the stack and jumps to its
entry; its last instruction jumps to that address, which is a word of the
stack and no literal. So the function's code is checked once, with only
its own slots of the stack known: the arguments and the return address
are its parameters, and the checker ends at a JUMP whose target is exactly
the return address (`retOk`). What lies under those slots is the
caller's, and no instruction reaches under the slots it is given
(`execI_under`), so what the function does it does with anything under it.

`FnCode` is what that gives, as a statement about the code alone: from the
entry, with the arguments and a return address that is a JUMPDEST in their
slots, the code comes to that address with the results in theirs, the
rest of the stack as it was. `fn_code` proves it from the check of the
body. `call_to` is the rule at a call: the tags above the JUMP are the
arguments, each exactly a node, and a literal return address; after it the
results are `wcall` nodes, and memory is forgotten.

Nothing here knows how a function's code was laid out, nor that it is
called from more than one place.
-/
import Adder.Loop

namespace Adder

variable {μ : Nat}

/-! ### What lies under a function's slots -/

/-- The machine with more of the stack under what it has. -/
def Machine.under (m : Machine) (below : List Nat) : Machine := ⟨m.pc, m.stack ++ below, m.mem⟩

theorem nth?_under {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (below : List α),
    nth? l k = some a → nth? (l ++ below) k = some a
  | [], _, _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, _, h => by simpa [nth?] using h
  | _ :: l, k + 1, a, below, h => by
      simp only [List.cons_append, nth?] at h ⊢
      exact nth?_under l k a below h

theorem setN_under {α : Type} : ∀ (l : List α) (k : Nat) (a b : α) (below : List α),
    nth? l k = some b → setN (l ++ below) k a = setN l k a ++ below
  | [], _, _, _, _, h => by simp [nth?] at h
  | _ :: _, 0, _, _, _, _ => rfl
  | x :: l, k + 1, a, b, below, h => by
      simp only [List.cons_append, setN, nth?] at h ⊢
      rw [setN_under l k a b below h]

theorem dupN_under {α : Type} (j : Nat) (l t below : List α) (h : dupN j l = some t) :
    dupN j (l ++ below) = some (t ++ below) := by
  unfold dupN at h ⊢
  split at h
  · rename_i v hv
    cases h
    rw [nth?_under l _ v below hv]
    rfl
  · cases h

theorem swapN_under {α : Type} (j : Nat) (l t below : List α) (h : swapN j l = some t) :
    swapN j (l ++ below) = some (t ++ below) := by
  unfold swapN at h ⊢
  split at h
  · rename_i a tl
    split at h
    · rename_i b hb
      cases h
      simp only [List.cons_append]
      rw [nth?_under tl _ b below hb, setN_under tl _ a b below hb]
    · cases h
  · cases h

/-- No instruction reaches under the slots it takes: what it does with a
    stack it does with anything under that stack. -/
theorem execI_under (cd : Call) (code : List Nat) (i : Instr) (nxt : Nat) (m m' : Machine) (below : List Nat)
    (h : execI cd code i nxt m = .next m') : execI cd code i nxt (m.under below) = .next (m'.under below) := by
  obtain ⟨pc, st, mem⟩ := m
  cases i
  case dup j =>
    simp only [execI, Machine.under] at h ⊢
    split at h
    · rename_i t ht
      cases h
      simp [dupN_under j st t below ht]
    · cases h
  case swap j =>
    simp only [execI, Machine.under] at h ⊢
    split at h
    · rename_i t ht
      cases h
      simp [swapN_under j st t below ht]
    · cases h
  all_goals
    simp only [execI, Machine.under] at h ⊢
    first
    | (cases h; rfl)
    | (split at h <;> first
        | (cases h; rfl)
        | cases h
        | (split at h <;> first
            | (cases h; simp_all)
            | cases h
            | (split at h <;> first | (cases h; simp_all) | cases h)))

theorem step_under (cd : Call) (code : List Nat) (m m' : Machine) (below : List Nat)
    (h : step cd code m = .next m') : step cd code (m.under below) = .next (m'.under below) := by
  unfold step at h ⊢
  split at h
  · rename_i i len hd
    have hd' : decode (drop (m.under below).pc code) = some (i, len) := hd
    rw [hd']
    exact execI_under cd code i _ m m' below h
  · cases h

theorem back_under {cd : Call} {code : List Nat} {Q : Machine → Prop} (hQ : Back cd code Q) (below : List Nat) :
    Back cd code (fun m => Q (m.under below)) :=
  fun m m' h q => hQ _ _ (step_under cd code m m' below h) q

/-! ### A parameter the body does not read -/

/-- No node reads parameter `k`. -/
def paramFree (k : Nat) : List Node → Bool
  | [] => true
  | n :: l =>
    (match n with
      | .var j => j != k
      | .wvar j => j != k
      | .pick _ _ j => j != k
      | _ => true) && paramFree k l

theorem evalFrom_env (μ : Nat) (cd : Call) (L : Loops) {env env' : Env} {k : Nat} (he : ∀ j, j ≠ k → env j = env' j) :
    ∀ (ns : List Node) (acc : List Nat), paramFree k ns = true →
      evalFrom μ cd L env ns acc = evalFrom μ cd L env' ns acc
  | [], _, _ => rfl
  | n :: ns, acc, h => by
      simp only [paramFree, Bool.and_eq_true] at h
      have hn : evalNode μ cd L env acc n = evalNode μ cd L env' acc n := by
        cases n <;> simp only [evalNode] <;> first
          | rfl
          | (rename_i j; rw [he j (by simpa using h.1)])
          | (rename_i t mk j; rw [he j (by simpa using h.1)])
      simp only [evalFrom, hn]
      exact evalFrom_env μ cd L he ns _ h.2

/-- A body that reads no parameter `k` means the same whatever that parameter is. -/
theorem den_env (μ : Nat) (cd : Call) (L : Loops) {env env' : Env} {k : Nat} (he : ∀ j, j ≠ k → env j = env' j)
    {g : List Node} (h : paramFree k g = true) (i : Nat) : den μ cd L env g i = den μ cd L env' g i := by
  unfold den eval
  rw [evalFrom_env μ cd L he g [] h]

theorem nth?_at : ∀ (l : List Nat) (i : Nat), i < l.length → nth? l i = some (nth l i)
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      simp only [nth?, nth]
      exact nth?_at l i (by simpa using h)

theorem nth_past : ∀ (l : List Nat) (i : Nat), l.length ≤ i → nth l i = 0
  | [], _, _ => rfl
  | _ :: l, 0, h => by simp at h
  | _ :: l, i + 1, h => by
      simp only [nth]
      exact nth_past l i (by simpa using h)

/-- The arguments with the return address after them are the arguments,
    but at the place after the last. -/
theorem callEnv_ret (args : List Nat) (ρ : Nat) : ∀ j, j ≠ args.length → callEnv (args ++ [ρ]) j = callEnv args j := by
  intro j hj
  unfold callEnv
  rcases Nat.lt_or_ge j args.length with h | h
  · exact nth_append_left args [ρ] j h
  · rw [nth_past args j h, nth_past (args ++ [ρ]) j (by simp; omega)]

/-! ### The end of a function -/

/-- `n` checked steps from `a` reach the function's last instruction: a JUMP
    to the return address, which is parameter `k`, with nothing on the
    stack but the results under it: slot `i` from the top is exactly the
    node `next` names for result `outs[i]`. -/
def retOk (μ : Nat) (c : Ctx) (next : List Nat) (k : Nat) (outs : List Nat) (n : Nat) (a : CState) (w : List Nat) : Bool :=
  match crun μ c n a w with
  | .at s =>
    match c.instr s.pc, s.tags with
    | some (.jump, _), .exact j :: ts =>
      decide (j = k) && all2 (fun t o => decide (o < next.length) && exactIs μ c t (nth next o)) ts outs
    | _, _ => false
  | _ => false

theorem exact_rel [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {next : List Nat} : ∀ (ts : List Tag) (outs : List Nat) (vs : List Nat),
      all2 (fun t o => decide (o < next.length) && exactIs μ c t (nth next o)) ts outs = true →
      Rel (TagOk μ cd L env g) ts vs →
      vs = outs.map (fun o => den μ cd L env g (nth next o)) ∧
        ∀ o, o ∈ outs → o < next.length ∧ den μ cd L env g (nth next o) < W
  | [], [], [], _, _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], [], _ :: _, _, h => by simp [Rel] at h
  | [], _ :: _, _, h, _ => by simp [all2] at h
  | _ :: _, [], _, h, _ => by simp [all2] at h
  | _ :: _, _ :: _, [], _, h => by simp [Rel] at h
  | t :: ts, o :: outs, v :: vs, h, hr => by
      simp only [all2, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlt, hex⟩, hrest⟩ := h
      obtain ⟨hv, hw⟩ := exactIs_sound hc hr.1 hex
      obtain ⟨ih, ihw⟩ := exact_rel hc ts outs vs hrest hr.2
      refine ⟨by simp [hv, ih], fun o' ho' => ?_⟩
      rcases List.mem_cons.mp ho' with rfl | h'
      · exact ⟨hlt, hv ▸ hw⟩
      · exact ihw o' h'

/-- RETURN TO THE CALLER. Checked steps to the function's last JUMP: what
    holds at the return address, with the results on the stack and
    whatever memory, holds from here. -/
theorem ret_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {next outs : List Nat} {k n : Nat} {a : CState} {w : List Nat}
    (h : retOk μ c next k outs n a w = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hρ : isDest c.code (env k) = true)
    (kont : ∀ mem', (∀ o, o ∈ outs → o < next.length ∧ den μ cd L env g (nth next o) < W) →
      Q ⟨env k, outs.map (fun o => den μ cd L env g (nth next o)), mem'⟩) : Q m := by
  unfold retOk at h
  split at h
  · rename_i s hrun
    refine crun_to hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun
    obtain ⟨spc, tags, mt⟩ := s
    obtain ⟨mpc, st, mem⟩ := m'
    obtain ⟨hpc, hst, hmem⟩ := hs'
    simp only at hpc hst h
    subst hpc
    split at h
    · rename_i len j ts hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hj, hall⟩ := h
      subst hj
      obtain ⟨v, vs, rfl, hv, hrest⟩ := rel_cons hst
      have hv' : v = env j := hv.1
      subst hv'
      obtain ⟨hvs, hw⟩ := exact_rel hc ts outs vs hall hrest
      subst hvs
      refine hQ _ _ ?_ (kont mem hw)
      simp [step, instr_decode hc hi, execI, hρ]
    · cases h
  · cases h

/-! ### A function's code -/

/-- What the code of a function does, as a statement about the code alone.
    Enter at `e` with the arguments and a return address in the function's
    slots, slot `i` from the top holding argument `ins[i]`, or the return
    address where `ins[i]` is the number of arguments; let that address be
    a JUMPDEST and those words be words. Then the code comes to the return
    address with the function's results in their slots, slot `i` holding
    result `outs[i]`, each a word, over whatever lay under the function's
    slots, and with whatever memory. It is said of every set of machines
    that holds of a machine where it holds of the next; `FnCode.returns`
    says it of reaching an outcome. -/
def FnCode (μ : Nat) (cd : Call) (code : List Nat) (Lb : Loops) (body : List Node) (next : List Nat)
    (k e : Nat) (ins outs : List Nat) : Prop :=
  ∀ (args : List Nat), args.length = k → ∀ (ρ : Nat), isDest code ρ = true →
    (∀ j, j ∈ ins → nth (args ++ [ρ]) j < W) →
    ∀ (below : List Nat) (mem : Nat → Nat) (Q : Machine → Prop), Back cd code Q →
      (∀ mem', (∀ o, o ∈ outs → nth (applied μ cd Lb body next args) o < W) →
        Q ⟨ρ, outs.map (nth (applied μ cd Lb body next args)) ++ below, mem'⟩) →
      Q ⟨e, ins.map (nth (args ++ [ρ])) ++ below, mem⟩

/-- FUNCTION. The same of reaching an outcome: if the call ends some way
    from the return address with the results on the stack, it ends that
    way from the function's entry with the arguments there. -/
theorem FnCode.returns {cd : Call} {code : List Nat} {Lb : Loops} {body : List Node} {next : List Nat}
    {k e : Nat} {ins outs : List Nat} (h : FnCode μ cd code Lb body next k e ins outs)
    (args : List Nat) (hk : args.length = k) (ρ : Nat) (hρ : isDest code ρ = true)
    (hw : ∀ j, j ∈ ins → nth (args ++ [ρ]) j < W) (below : List Nat) (mem : Nat → Nat) (out : Outcome)
    (hafter : ∀ mem', Reaches cd code ⟨ρ, outs.map (nth (applied μ cd Lb body next args)) ++ below, mem'⟩ out) :
    Reaches cd code ⟨e, ins.map (nth (args ++ [ρ])) ++ below, mem⟩ out :=
  h args hk ρ hρ hw below mem _ (back_reaches cd code out) (fun mem' _ => hafter mem')

theorem rel_exact {cd : Call} {L : Loops} {g : List Node} (xs : List Nat) :
    ∀ (ins : List Nat), (∀ j, j ∈ ins → nth xs j < W) →
      Rel (TagOk μ cd L (callEnv xs) g) (ins.map Tag.exact) (ins.map (nth xs))
  | [], _ => by simp [Rel]
  | j :: ins, h => ⟨⟨rfl, h j (by simp)⟩, rel_exact xs ins (fun j' hj' => h j' (by simp [hj']))⟩

theorem map_congr_mem {f g : Nat → Nat} : ∀ (l : List Nat), (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by simp [h a (by simp), map_congr_mem l (fun x hx => h x (by simp [hx]))]

/-- The code of a function is what its checked body says. `hbody` is the
    check of the body from its entry, with the arguments and the return
    address its parameters, to its last JUMP. -/
theorem fn_code [Modulus μ] {cd : Call} {Lb : Loops} {body : List Node} {c : Ctx} {next : List Nat}
    {k e : Nat} {ins outs : List Nat} (hfree : paramFree k body = true)
    (hbody : ∀ (args : List Nat), args.length = k → ∀ (ρ : Nat), isDest c.code ρ = true →
      ∀ (Q : Machine → Prop), Back cd c.code Q →
      ∀ m, StateOk μ cd Lb (callEnv (args ++ [ρ])) body ⟨e, ins.map Tag.exact, []⟩ m →
        (∀ mem', (∀ o, o ∈ outs → o < next.length ∧ den μ cd Lb (callEnv (args ++ [ρ])) body (nth next o) < W) →
          Q ⟨ρ, outs.map (fun o => den μ cd Lb (callEnv (args ++ [ρ])) body (nth next o)), mem'⟩) → Q m) :
    FnCode μ cd c.code Lb body next k e ins outs := by
  intro args hk ρ hρ hw below mem Q hQ kont
  have henv : ∀ i, den μ cd Lb (callEnv (args ++ [ρ])) body i = den μ cd Lb (callEnv args) body i :=
    fun i => den_env μ cd Lb (fun j hj => callEnv_ret args ρ j (by rw [hk]; exact hj)) hfree i
  have hres : ∀ o, o < next.length → nth (applied μ cd Lb body next args) o = den μ cd Lb (callEnv args) body (nth next o) := by
    intro o ho
    unfold applied
    exact nth_map _ next o (nth next o) (nth?_at next o ho)
  refine hbody args hk ρ hρ (fun m => Q (m.under below)) (back_under hQ below)
    ⟨e, ins.map (nth (args ++ [ρ])), mem⟩ ⟨rfl, rel_exact (args ++ [ρ]) ins hw, memOk_nil' mem⟩ (fun mem' hout => ?_)
  show Q ⟨ρ, outs.map (fun o => den μ cd Lb (callEnv (args ++ [ρ])) body (nth next o)) ++ below, mem'⟩
  have hsame : outs.map (fun o => den μ cd Lb (callEnv (args ++ [ρ])) body (nth next o)) =
      outs.map (nth (applied μ cd Lb body next args)) :=
    map_congr_mem outs (fun o ho => by rw [henv, hres o (hout o ho).1])
  rw [hsame]
  exact kont mem' (fun o ho => by rw [hres o (hout o ho).1, ← henv]; exact (hout o ho).2)

/-! ### A call -/

/-- One slot of a function at a call, for parameter `j`: the literal `r` for
    the return address, the parameter after the arguments, or exactly the
    node `args` names for argument `j`. -/
def slotOk (μ : Nat) (c : Ctx) (args : List Nat) (r j : Nat) (t : Tag) : Bool :=
  if j = args.length then decide (t = .lit r) else decide (j < args.length) && exactIs μ c t (nth args j)

/-- The function's slots at a call, from the top: each is exactly the node
    `args` names for the argument the slot is for, or, for the return
    address, the literal `r`. The tags under the slots, if they are so. -/
def frameOk (μ : Nat) (c : Ctx) (args : List Nat) (r : Nat) : List Nat → List Tag → Option (List Tag)
  | [], ts => some ts
  | j :: ins, t :: ts => if slotOk μ c args r j t = true then frameOk μ c args r ins ts else none
  | _ :: _, [] => none

/-- Result nodes `res`: node `res[i]` is result `outs[i]` of function `f` on `args`. -/
def resultsOk (c : Ctx) (f : Nat) (args : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | n :: res, o :: outs =>
    (match c.node n with
      | some (.wcall f' args' j) => decide (f' = f) && decide (args' = args) && decide (j = o) && allBelowB n args
      | _ => false) && resultsOk c f args res outs
  | _, _ => false

/-- A call of function `f`: state `a` is at a JUMP to its entry `e`, a
    JUMPDEST, with the function's slots on top, the arguments exactly the
    nodes `args` and the return address the literal `r`, a JUMPDEST and a
    word. State `b` is at `r` with the results in their slots, each the
    `wcall` node `res` names, over the tags that lay under the function's
    slots; of memory it remembers nothing. -/
def callOk (μ : Nat) (c : Ctx) (f : Nat) (args ins outs res : List Nat) (e r : Nat) (a b : CState) : Bool :=
  match c.instr a.pc, a.tags with
  | some (.jump, _), .lit e' :: ts =>
    match frameOk μ c args r ins ts with
    | some rest =>
      decide (e' = e) && c.dest e && c.dest r && decide (r < W) && resultsOk c f args res outs &&
        decide (b = ⟨r, res.map Tag.is ++ rest, []⟩)
    | none => false
  | _, _ => false

theorem rel_append {α β : Type} {R : α → β → Prop} : ∀ (as : List α) (vs : List β) {bs : List α} {ws : List β},
    Rel R as vs → Rel R bs ws → Rel R (as ++ bs) (vs ++ ws)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => by simp [Rel] at h
  | _ :: _, [], _, _, h, _ => by simp [Rel] at h
  | _ :: as, _ :: vs, _, _, h, h' => ⟨h.1, rel_append as vs h.2 h'⟩

theorem frame_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {args : List Nat} {r : Nat} (hr : r < W) :
    ∀ (ins : List Nat) (ts rest : List Tag) (st : List Nat), frameOk μ c args r ins ts = some rest →
      Rel (TagOk μ cd L env g) ts st →
      ∃ below, st = ins.map (nth (args.map (den μ cd L env g) ++ [r])) ++ below ∧
        (∀ j, j ∈ ins → nth (args.map (den μ cd L env g) ++ [r]) j < W) ∧ Rel (TagOk μ cd L env g) rest below
  | [], ts, rest, st, h, hrel => by
      simp only [frameOk] at h
      cases h
      exact ⟨st, rfl, fun _ hj => by simp at hj, hrel⟩
  | j :: ins, [], _, _, h, _ => by simp [frameOk] at h
  | j :: ins, t :: ts, rest, st, h, hrel => by
      simp only [frameOk] at h
      split at h
      · rename_i hslot
        obtain ⟨v, st', rfl, hv, hrest⟩ := rel_cons hrel
        obtain ⟨below, rfl, hw, hbelow⟩ := frame_sound hc hr ins ts rest st' h hrest
        have hval : v = nth (args.map (den μ cd L env g) ++ [r]) j ∧ v < W := by
          unfold slotOk at hslot
          split at hslot
          · rename_i hj
            have ht : t = .lit r := by simpa using hslot
            subst ht hj
            have hv' : v = r := hv
            have := nth_append_length (args.map (den μ cd L env g)) r
            rw [List.length_map] at this
            exact ⟨by rw [this]; exact hv', hv' ▸ hr⟩
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hslot
            obtain ⟨ev, hw⟩ := exactIs_sound hc hv hslot.2
            refine ⟨?_, hw⟩
            rw [nth_append_left _ _ _ (by rw [List.length_map]; exact hslot.1),
              nth_map _ args j (nth args j) (nth?_at args j hslot.1)]
            exact ev
        refine ⟨below, by simp [hval.1], fun j' hj' => ?_, hbelow⟩
        rcases List.mem_cons.mp hj' with rfl | h'
        · exact hval.1 ▸ hval.2
        · exact hw j' h'
      · cases h

theorem results_rel {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {f : Nat} {args : List Nat} :
    ∀ (res outs : List Nat), resultsOk c f args res outs = true →
      (∀ o, o ∈ outs → nth (L.called f (args.map (den μ cd L env g))) o < W) →
      Rel (TagOk μ cd L env g) (res.map Tag.is) (outs.map (nth (L.called f (args.map (den μ cd L env g)))))
  | [], [], _, _ => by simp [Rel]
  | [], _ :: _, h, _ => by simp [resultsOk] at h
  | _ :: _, [], h, _ => by simp [resultsOk] at h
  | n :: res, o :: outs, h, hw => by
      simp only [resultsOk, Bool.and_eq_true] at h
      obtain ⟨hn, hrest⟩ := h
      refine ⟨?_, results_rel hc res outs hrest (fun o' ho' => hw o' (by simp [ho']))⟩
      split at hn
      · rename_i f' args' j hnode
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hbelow⟩ := hn
        exact ⟨(den_wcall μ cd L env g (ctx_node hc hnode) (allBelowB_sound _ hbelow)).symm, hw j (by simp)⟩
      · cases hn

/-- CALL. From a state at a call of a function whose code is as `FnCode`
    says, and which the kernel's nodes mean as that body applied: what
    holds from the state after the call holds from here. -/
theorem call_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {Lb : Loops} {body : List Node} {next : List Nat}
    {f e r : Nat} {args ins outs res : List Nat} {a b : CState}
    (hfn : FnCode μ cd c.code Lb body next args.length e ins outs)
    (hL : ∀ xs, L.called f xs = applied μ cd Lb body next xs)
    (h : callOk μ c f args ins outs res e r a b = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (kont : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m := by
  obtain ⟨apc, atags, amem⟩ := a
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, _⟩ := hm
  simp only at hpc hst
  subst hpc
  unfold callOk at h
  split at h
  · rename_i len e' ts hi htags
    simp only at htags
    subst htags
    split at h
    · rename_i rest hframe
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, hde⟩, hdr⟩, hr⟩, hres⟩, rfl⟩ := h
      obtain ⟨st', rfl, hst'⟩ := rel_lit hst
      obtain ⟨below, rfl, hw, hbelow⟩ := frame_sound hc hr ins ts rest st' hframe hst'
      -- The JUMP to the entry, then the function, then the state after the call.
      refine hQ _ ⟨e', ins.map (nth (args.map (den μ cd L env g) ++ [r])) ++ below, mem⟩ ?_ ?_
      · simp [step, instr_decode hc hi, execI, dest_sound hc hde]
      · refine hfn (args.map (den μ cd L env g)) (by simp) r (dest_sound hc hdr) hw below mem Q hQ (fun mem' hout => ?_)
        refine kont _ ⟨rfl, ?_, memOk_nil' mem'⟩
        rw [← hL]
        exact rel_append _ _ (results_rel hc res outs hres (fun o ho => by rw [hL]; exact hout o ho)) hbelow
    · cases h
  · cases h

/-- RETURN, in a function's body, whose parameters are the arguments and,
    after them, the return address. -/
theorem ret_fn [Modulus μ] {cd : Call} {L : Loops} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {next outs : List Nat} {k n : Nat} {a : CState} {w : List Nat}
    (h : retOk μ c next k outs n a w = true) {args : List Nat} {ρ : Nat} {m : Machine}
    (hm : StateOk μ cd L (callEnv (args ++ [ρ])) g a m) (hk : args.length = k) (hρ : isDest c.code ρ = true)
    (kont : ∀ mem', (∀ o, o ∈ outs → o < next.length ∧ den μ cd L (callEnv (args ++ [ρ])) g (nth next o) < W) →
      Q ⟨ρ, outs.map (fun o => den μ cd L (callEnv (args ++ [ρ])) g (nth next o)), mem'⟩) : Q m := by
  have henv : callEnv (args ++ [ρ]) k = ρ := by
    subst hk
    exact nth_append_length args ρ
  refine ret_to hc hQ h hm (by rw [henv]; exact hρ) (fun mem' hw => ?_)
  rw [henv]
  exact kont mem' hw

/-! ### What a piece of code does not reach

A loop's code sees its state and the literals under it. What else lies on
the stack, a value read after the loop or a function's return address, is
put aside while the loop is followed: no instruction reaches under the
slots it takes (`step_under`), so the loop does the same over it. -/

/-- State `top` is `a` with only its first `n` slots, and `after` is `b`
    over the slots of `a` that were put aside. -/
def underOk (n : Nat) (a top b after : CState) : Bool :=
  decide (top = ⟨a.pc, a.tags.take n, a.mem⟩) && decide (after = ⟨b.pc, b.tags ++ a.tags.drop n, b.mem⟩)

theorem rel_split {α β : Type} {R : α → β → Prop} : ∀ (n : Nat) (ts : List α) (st : List β), Rel R ts st →
    ∃ s1 s2, st = s1 ++ s2 ∧ Rel R (ts.take n) s1 ∧ Rel R (ts.drop n) s2
  | 0, ts, st, h => ⟨[], st, rfl, by simp [Rel], by simpa using h⟩
  | _ + 1, [], [], _ => ⟨[], [], rfl, by simp [Rel], by simp [Rel]⟩
  | _ + 1, [], _ :: _, h => by simp [Rel] at h
  | _ + 1, _ :: _, [], h => by simp [Rel] at h
  | n + 1, t :: ts, v :: st, h => by
      obtain ⟨s1, s2, rfl, h1, h2⟩ := rel_split n ts st h.2
      exact ⟨v :: s1, s2, rfl, ⟨h.1, h1⟩, h2⟩

/-- UNDER. What is proved of the code from the top slots of a state alone,
    for every set of machines that goes back a step, holds over the slots
    under them, which come out as they were. -/
theorem under_to {cd : Call} {L : Loops} {env : Env} {g : List Node} {code : List Nat}
    {Q : Machine → Prop} (hQ : Back cd code Q) {n : Nat} {a top b after : CState}
    (h : underOk n a top b after = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hin : ∀ (Q' : Machine → Prop), Back cd code Q' → ∀ m0, StateOk μ cd L env g top m0 →
      (∀ m1, StateOk μ cd L env g b m1 → Q' m1) → Q' m0)
    (kont : ∀ m', StateOk μ cd L env g after m' → Q m') : Q m := by
  simp only [underOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hm
  obtain ⟨s1, s2, rfl, h1, h2⟩ := rel_split n a.tags st hst
  refine hin (fun m => Q (m.under s2)) (back_under hQ s2) ⟨mpc, s1, mem⟩ ⟨hpc, h1, hmem⟩ (fun m1 hm1 => ?_)
  obtain ⟨m1pc, st1, mem1⟩ := m1
  obtain ⟨hpc1, hst1, hmem1⟩ := hm1
  exact kont _ ⟨hpc1, rel_append _ _ hst1 h2, hmem1⟩

/-! ### A body by its nodes

What body `b` of a kernel computes, stated with the body's nodes and next
values as they are named, and not as the parts of the body found: a
generated file's types then match as written, and Lean's elaborator does
not unfold a body of a thousand nodes to compare it with itself. -/

theorem calledOf_body (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies f = some ⟨nodes, next⟩) (args : List Nat) :
    (loopsOf μ cd bodies).called f args = applied μ cd (loopsBelow μ cd bodies f) nodes next args :=
  calledOf_at μ cd h args

theorem calledBelow_body (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies f = some ⟨nodes, next⟩) (n : Nat) (hf : f < n) (args : List Nat) :
    (loopsBelow μ cd bodies n).called f args = applied μ cd (loopsBelow μ cd bodies f) nodes next args :=
  calledBelow_at μ cd h n hf args

theorem turnedOf_body (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies b = some ⟨nodes, next⟩) {size : Nat} (hs : next.length = size) (r : Nat) (σ : List Nat) :
    (loopsOf μ cd bodies).turned b r σ = turns μ cd (loopsBelow μ cd bodies b) nodes next size r σ := by
  subst hs
  exact loopsOf_at μ cd h r σ

theorem turnedBelow_body (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies b = some ⟨nodes, next⟩) {size : Nat} (hs : next.length = size) (n : Nat) (hb : b < n)
    (r : Nat) (σ : List Nat) :
    (loopsBelow μ cd bodies n).turned b r σ = turns μ cd (loopsBelow μ cd bodies b) nodes next size r σ := by
  subst hs
  exact loopsBelow_at μ cd h n hb r σ

end Adder
