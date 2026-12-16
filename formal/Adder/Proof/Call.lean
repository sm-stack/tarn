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
rest of the stack as it was, and memory as it was outside the region the
function may write. `fn_code` proves it from the check of the body, each
piece of which adds writes only in that region (`Frame.lean`). `call_to`
is the rule at a call: the tags above the JUMP are the arguments, each
exactly a node, and a literal return address; after it the results are
`wcall` nodes, and of memory the caller remembers what it did, under a
write no longer known over each stretch of the region (`gone`): a write
the function may have run over is hidden and not dropped, so that no
older write shows again.

A function may be given an address too, the parameter after its return
address, and write its results from there on, leaving none on the stack.
It asks bounds of the address, which each call owes (`callOk`: a literal
within them); its region then has stretches past the address (`Span`); and
`FnCode` says that where the function's writes at its last JUMP, read
with the address given, find bytes of a node of its body, memory holds
those bytes of what the node is on the arguments (`landed`). After the
call the caller remembers them as writes at literal offsets, each of a
`wcall` node (`landOk`, `memOk_land`), over the writes no longer known.

Nothing here knows how a function's code was laid out, nor that it is
called from more than one place.
-/
import Adder.Proof.Frame

namespace Adder.Kernel

variable {μ : Nat}

/-! ### What lies under a function's slots -/

/-- The machine with more of the stack under what it has. -/
def _root_.Adder.Machine.under (m : Machine) (below : List Nat) : Machine := ⟨m.pc, m.stack ++ below, m.mem⟩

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
  case staticcall =>
    simp only [execI, Machine.under] at h ⊢
    split at h
    · split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h <;> cases h <;> simp_all
      · split at h <;> cases h
    · cases h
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

theorem Through.under {cd code m n} (h : Through cd code m n) (below : List Nat) :
    Through cd code (m.under below) (n.under below) := by
  intro rest out
  simpa [Machine.under] using h (below ++ rest) out

theorem back_under {cd : Call} {code : List Nat} {Q : Machine → Prop} (hQ : Back cd code Q) (below : List Nat) :
    Back cd code (fun m => Q (m.under below)) :=
  ⟨fun m m' h q => hQ _ _ (step_under cd code m m' below h) q,
   fun _ _ h q => hQ.through _ _ (h.under below) q⟩

theorem backIn_under {cd : Call} {code : List Nat} {R : Region} {Q : Machine → Prop} (hQ : BackIn cd code R Q)
    (below : List Nat) : BackIn cd code R (fun m => Q (m.under below)) :=
  ⟨fun m m' h hk q => hQ _ _ (step_under cd code m m' below h) hk q,
   fun _ _ h hk q => hQ.through _ _ (h.under below) hk q⟩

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

theorem evalFrom_env (μ : Nat) (cd : Call) (L : Loops) {env env' : Env} {k : Nat} (he : ∀ j, j ≠ k → env j = env' j)
    (ha : env.arr = env'.arr) :
    ∀ (ns : List Node) (acc : List Nat) (aacc : List (List Nat)), paramFree k ns = true →
      evalFrom μ cd L env ns acc aacc = evalFrom μ cd L env' ns acc aacc
  | [], _, _, _ => rfl
  | n :: ns, acc, aacc, h => by
      simp only [paramFree, Bool.and_eq_true] at h
      have hn : evalNode μ cd L env acc aacc n = evalNode μ cd L env' acc aacc n := by
        cases n <;> simp only [evalNode] <;> first
          | rfl
          | rw [ha]
          | (rename_i j; rw [he j (by simpa using h.1)])
          | (rename_i t mk j; rw [he j (by simpa using h.1)])
      simp only [evalFrom, hn]
      exact evalFrom_env μ cd L he ha ns _ _ h.2

/-- A body that reads no parameter `k` means the same whatever that parameter is. -/
theorem den_env (μ : Nat) (cd : Call) (L : Loops) {env env' : Env} {k : Nat} (he : ∀ j, j ≠ k → env j = env' j)
    (ha : env.arr = env'.arr) {g : List Node} (h : paramFree k g = true) (i : Nat) : den μ cd L env g i = den μ cd L env' g i := by
  unfold den eval
  rw [evalFrom_env μ cd L he ha g [] [] h]

theorem nth?_at : ∀ (l : List Nat) (i : Nat), i < l.length → nth? l i = some (nth l i)
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      simp only [nth?, nth]
      exact nth?_at l i (by simpa using h)

/-- The arguments with the return address and the address to write at
    after them are the arguments, but at those two places. -/
theorem callEnv_hidden (args : List Nat) (ρ δ : Nat) :
    ∀ j, j ≠ args.length → j ≠ args.length + 1 → wcallEnv (args ++ [ρ, δ]) j = wcallEnv args j := by
  intro j h1 h2
  show nth (args ++ [ρ, δ]) j = nth args j
  rcases Nat.lt_or_ge j args.length with h | h
  · exact nth_append_left args [ρ, δ] j h
  · rw [nth_past args j h, nth_past (args ++ [ρ, δ]) j (by simp; omega)]

theorem nth_ret (args : List Nat) (ρ δ : Nat) : nth (args ++ [ρ, δ]) args.length = ρ := by
  have e : args ++ [ρ, δ] = (args ++ [ρ]) ++ [δ] := by simp
  rw [e, nth_append_left (args ++ [ρ]) [δ] args.length (by simp)]
  exact nth_append_length args ρ

theorem nth_base (args : List Nat) (ρ δ : Nat) : nth (args ++ [ρ, δ]) (args.length + 1) = δ := by
  have e : args ++ [ρ, δ] = (args ++ [ρ]) ++ [δ] := by simp
  have h := nth_append_length (args ++ [ρ]) δ
  rw [List.length_append] at h
  rw [e]
  exact h

/-- A body that reads neither parameter `k` nor the one after it means the
    same whatever those two are. -/
theorem den_hidden (μ : Nat) (cd : Call) (L : Loops) {env env' : Env} {k : Nat}
    (he : ∀ j, j ≠ k → j ≠ k + 1 → env j = env' j) (ha : env.arr = env'.arr) {g : List Node}
    (h : paramFree k g = true) (h' : paramFree (k + 1) g = true) (i : Nat) :
    den μ cd L env g i = den μ cd L env' g i := by
  have h1 := den_env μ cd L (env := env) (env' := { word := fun j => if j = k then env' j else env j, arr := env.arr }) (k := k)
    (fun j hj => by show env j = if j = k then env' j else env j; simp [hj]) rfl h i
  have h2 := den_env μ cd L (env := { word := fun j => if j = k then env' j else env j, arr := env.arr }) (env' := env') (k := k + 1)
    (fun j hj => by
      show (if j = k then env' j else env j) = env' j
      by_cases hk : j = k
      · simp [hk]
      · simp only [hk, ite_false]
        exact he j hk hj) ha h' i
  exact h1.trans h2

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

/-- RETURN TO THE CALLER, in a region: the state is at the function's last
    JUMP. What holds at the return address, with the results on the stack
    and memory as that state remembers it, holds from here. -/
theorem ret_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q) {next outs : List Nat} {k : Nat} {a : CState}
    (h : retOk μ c next k outs 0 a [] = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hρ : isDest c.code (env k) = true)
    (kont : ∀ mem', (∀ o, o ∈ outs → o < next.length ∧ den μ cd L env g (nth next o) < W) →
      MemOk μ cd L env g a.mem mem' →
      Q ⟨env k, outs.map (fun o => den μ cd L env g (nth next o)), mem'⟩) : Q m := by
  simp only [retOk, crun] at h
  obtain ⟨spc, tags, mt⟩ := a
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hm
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
    refine hQ _ _ ?_ (Kept.refl R mem) (kont mem hw hmem)
    simp [step, instr_decode hc hi, execI, hρ]
  · cases h

/-- The same in a function's body, whose parameters are the arguments and,
    after them, the return address and the address to write at. -/
theorem ret_fn_in [Modulus μ] {cd : Call} {L : Loops} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {R : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code R Q) {next outs : List Nat} {k : Nat} {a : CState}
    (h : retOk μ c next k outs 0 a [] = true) {args : List Nat} {ρ δ : Nat} {m : Machine}
    (hm : StateOk μ cd L (wcallEnv (args ++ [ρ, δ])) g a m) (hk : args.length = k) (hρ : isDest c.code ρ = true)
    (kont : ∀ mem', (∀ o, o ∈ outs → o < next.length ∧ den μ cd L (wcallEnv (args ++ [ρ, δ])) g (nth next o) < W) →
      MemOk μ cd L (wcallEnv (args ++ [ρ, δ])) g a.mem mem' →
      Q ⟨ρ, outs.map (fun o => den μ cd L (wcallEnv (args ++ [ρ, δ])) g (nth next o)), mem'⟩) : Q m := by
  have henv : wcallEnv (args ++ [ρ, δ]) k = ρ := by
    subst hk
    exact nth_ret args ρ δ
  refine ret_in hc hQ h hm (by rw [henv]; exact hρ) (fun mem' hw hE => ?_)
  rw [henv]
  exact kont mem' hw hE

/-! ### A function's code -/

/-- The `n` bytes of the memory remembered as `E` from offset `o` on, read
    with `asm` told, are bytes `f` and on of a word that is exactly node
    `x`. -/
def landed (asm : Option Given) (E : List Seg) (x : Nat) : Nat → Nat → Nat → Bool
  | _, _, 0 => true
  | o, f, n + 1 => decide (byteTag asm E o = some (.is x, f)) && landed asm E x (o + 1) (f + 1) n

theorem landed_get {asm : Option Given} {E : List Seg} {x : Nat} : ∀ (n o f : Nat), landed asm E x o f n = true →
    ∀ i, i < n → byteTag asm E (o + i) = some (.is x, f + i)
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, o, f, h, i, hi => by
      simp only [landed, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => simpa using h.1
      | succ i =>
        have := landed_get n (o + 1) (f + 1) h.2 i (by omega)
        rwa [show o + 1 + i = o + (i + 1) by omega, show f + 1 + i = f + (i + 1) by omega] at this

/-- The tag of a function's slot at its entry, for parameter `j`: the
    address to write at, the parameter after the return address, with the
    bounds whoever calls owes; any other, exactly the parameter. -/
def entryTag (k lo hi : Nat) (j : Nat) : Tag := if j = k + 1 then .base j 0 lo hi else .exact j

theorem rel_entry {cd : Call} {L : Loops} {g : List Node} (xs : List Nat) {k lo hi : Nat}
    (hb : lo ≤ nth xs (k + 1) ∧ nth xs (k + 1) < hi ∧ hi ≤ W) :
    ∀ (ins : List Nat), (∀ j, j ∈ ins → nth xs j < W) →
      Rel (TagOk μ cd L (wcallEnv xs) g) (ins.map (entryTag k lo hi)) (ins.map (nth xs))
  | [], _ => by simp [Rel]
  | j :: ins, h => by
      refine ⟨?_, rel_entry xs hb ins (fun j' hj' => h j' (by simp [hj']))⟩
      unfold entryTag
      split
      · rename_i hj
        subst hj
        exact ⟨rfl, hb.1, hb.2.1, hb.2.2⟩
      · exact ⟨rfl, h j (by simp)⟩

/-- What the code of a function does, as a statement about the code alone.
    Enter at `e` with the function's slots on top: slot `i` holds argument
    `ins[i]`, or the return address where `ins[i]` is the number of
    arguments, or, one past that, an address `δ` to write at. Let the
    return address be a JUMPDEST, `δ` at least `lo` and below `hi`, and
    those words be words. Then the code comes to the return address with
    the function's results in their slots, slot `i` holding result
    `outs[i]`, each a word, over whatever lay under the function's slots.
    Memory is as it was outside the stretches `R` and the stretches `P`
    past `δ`; and where the writes `E`, read with `δ` given, find bytes of
    a node of the function's body, memory holds those bytes of what the
    node is on the arguments. It is said of every set of machines that
    holds of a machine where it holds of the next; `FnCode.returns` says
    it of reaching an outcome, for a function that is given no address. -/
def FnCode (μ : Nat) (cd : Call) (code : List Nat) (Lb : Loops) (body : List Node) (next : List Nat)
    (k e : Nat) (ins outs : List Nat) (R : Region) (P : Span) (lo hi : Nat) (E : List Seg) : Prop :=
  ∀ (args : List Nat), args.length = k → ∀ (ρ : Nat), isDest code ρ = true → ∀ (δ : Nat), lo ≤ δ → δ < hi →
    (∀ j, j ∈ ins → nth (args ++ [ρ, δ]) j < W) →
    ∀ (below : List Nat) (mem : Nat → Nat) (Q : Machine → Prop),
      BackIn cd code (spanAt (wcallEnv (args ++ [ρ, δ])) P ++ R) Q →
      (∀ mem', Kept (spanAt (wcallEnv (args ++ [ρ, δ])) P ++ R) mem mem' →
        (∀ o, o ∈ outs → nth (wapplied μ cd Lb body next args) o < W) →
        (∀ x o f n, landed (some (.base (k + 1) δ)) E x o f n = true → ∀ i, i < n →
          den μ cd Lb (wcallEnv args) body x < W ∧
            mem' (o + i) % 256 = (bytesOf 32 (den μ cd Lb (wcallEnv args) body x)).getD (f + i) 0) →
        Q ⟨ρ, outs.map (nth (wapplied μ cd Lb body next args)) ++ below, mem'⟩) →
      Q ⟨e, ins.map (nth (args ++ [ρ, δ])) ++ below, mem⟩

theorem map_congr_mem {f g : Nat → Nat} : ∀ (l : List Nat), (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by simp [h a (by simp), map_congr_mem l (fun x hx => h x (by simp [hx]))]

/-- FUNCTION. The same of reaching an outcome, for a function that writes
    nowhere past an address and takes none: if the call ends some way from
    the return address with the results on the stack, whatever memory
    holds in the region the function may write and with the rest of memory
    as it was, it ends that way from the function's entry with the
    arguments there. -/
theorem FnCode.returns {cd : Call} {code : List Nat} {Lb : Loops} {body : List Node} {next : List Nat}
    {k e lo hi : Nat} {ins outs : List Nat} {R : Region} {E : List Seg}
    (h : FnCode μ cd code Lb body next k e ins outs R [] lo hi E) (hlo : lo < hi)
    (hins : ∀ j, j ∈ ins → j ≤ k)
    (args : List Nat) (hk : args.length = k) (ρ : Nat) (hρ : isDest code ρ = true)
    (hw : ∀ j, j ∈ ins → nth (args ++ [ρ]) j < W) (below : List Nat) (mem : Nat → Nat) (out : Outcome)
    (hafter : ∀ mem', Kept R mem mem' →
      Reaches cd code ⟨ρ, outs.map (nth (wapplied μ cd Lb body next args)) ++ below, mem'⟩ out) :
    Reaches cd code ⟨e, ins.map (nth (args ++ [ρ])) ++ below, mem⟩ out := by
  have hsame : ∀ j, j ∈ ins → nth (args ++ [ρ, lo]) j = nth (args ++ [ρ]) j := fun j hj => by
    have e : args ++ [ρ, lo] = (args ++ [ρ]) ++ [lo] := by simp
    rw [e]
    exact nth_append_left (args ++ [ρ]) [lo] j (by have := hins j hj; simp; omega)
  have := h args hk ρ hρ lo (Nat.le_refl _) hlo (fun j hj => by rw [hsame j hj]; exact hw j hj) below mem
    (fun m => Reaches cd code m out) ((back_reaches cd code out).within _)
    (fun mem' hkept _ _ => hafter mem' hkept)
  rwa [map_congr_mem ins hsame] at this

/-- Where the writes remembered find bytes of a node, memory holds them. -/
theorem land_bytes {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    (ha : AsmOk μ cd L env g asm) {E : List Seg} {mem : Nat → Nat} (hE : MemOk μ cd L env g E mem)
    {x o f n : Nat} (h : landed asm E x o f n = true) (i : Nat) (hi : i < n) :
    den μ cd L env g x < W ∧ mem (o + i) % 256 = (bytesOf 32 (den μ cd L env g x)).getD (f + i) 0 := by
  obtain ⟨v, hv, hb⟩ := (hE asm ha).2 (o + i) (.is x) (f + i) (landed_get n o f h i hi)
  have hv' : v = den μ cd L env g x := hv.1
  subst hv'
  exact ⟨hv.2, hb⟩

/-- The code of a function is what its checked body says. `hbody` is the
    check of the body from its entry, with the arguments, the return
    address and the address to write at its parameters, to its last JUMP:
    of every set of machines that goes back a step that keeps memory
    outside the function's region, which is how the body is known to
    write nowhere else. -/
theorem fn_code [Modulus μ] {cd : Call} {Lb : Loops} {body : List Node} {c : Ctx} {next : List Nat}
    {k e lo hi : Nat} {ins outs : List Nat} {R : Region} {P : Span} {E : List Seg}
    (hfree : paramFree k body = true) (hfree' : paramFree (k + 1) body = true) (hhi : hi ≤ W)
    (hbody : ∀ (args : List Nat), args.length = k → ∀ (ρ : Nat), isDest c.code ρ = true →
      ∀ (δ : Nat), lo ≤ δ → δ < hi →
      ∀ (Q : Machine → Prop), BackIn cd c.code (spanAt (wcallEnv (args ++ [ρ, δ])) P ++ R) Q →
      ∀ m, StateOk μ cd Lb (wcallEnv (args ++ [ρ, δ])) body ⟨e, ins.map (entryTag k lo hi), []⟩ m →
        (∀ mem', (∀ o, o ∈ outs → o < next.length ∧ den μ cd Lb (wcallEnv (args ++ [ρ, δ])) body (nth next o) < W) →
          MemOk μ cd Lb (wcallEnv (args ++ [ρ, δ])) body E mem' →
          Q ⟨ρ, outs.map (fun o => den μ cd Lb (wcallEnv (args ++ [ρ, δ])) body (nth next o)), mem'⟩) → Q m) :
    FnCode μ cd c.code Lb body next k e ins outs R P lo hi E := by
  intro args hk ρ hρ δ hlo hlt hw below mem Q hQ kont
  have henv : ∀ i, den μ cd Lb (wcallEnv (args ++ [ρ, δ])) body i = den μ cd Lb (wcallEnv args) body i :=
    fun i => den_hidden μ cd Lb
      (fun j h1 h2 => callEnv_hidden args ρ δ j (by rw [hk]; exact h1) (by rw [hk]; exact h2)) rfl hfree hfree' i
  have hres : ∀ o, o < next.length → nth (wapplied μ cd Lb body next args) o = den μ cd Lb (wcallEnv args) body (nth next o) := by
    intro o ho
    unfold wapplied
    exact nth_map _ next o (nth next o) (nth?_at next o ho)
  have hbase : nth (args ++ [ρ, δ]) (k + 1) = δ := by
    subst hk
    exact nth_base args ρ δ
  -- What is proved of the body is proved of the machines where memory
  -- outside the region is still as it was at the entry.
  refine hbody args hk ρ hρ δ hlo hlt
    (fun m => Kept (spanAt (wcallEnv (args ++ [ρ, δ])) P ++ R) mem m.mem → Q (m.under below))
    ((backIn_under hQ below).kept mem) ⟨e, ins.map (nth (args ++ [ρ, δ])), mem⟩
    ⟨rfl, rel_entry (args ++ [ρ, δ]) ⟨by rw [hbase]; exact hlo, by rw [hbase]; exact hlt, hhi⟩ ins hw, memOk_nil' mem⟩
    (fun mem' hout hE hkept => ?_) (Kept.refl _ mem)
  show Q ⟨ρ, outs.map (fun o => den μ cd Lb (wcallEnv (args ++ [ρ, δ])) body (nth next o)) ++ below, mem'⟩
  have hsame : outs.map (fun o => den μ cd Lb (wcallEnv (args ++ [ρ, δ])) body (nth next o)) =
      outs.map (nth (wapplied μ cd Lb body next args)) :=
    map_congr_mem outs (fun o ho => by rw [henv, hres o (hout o ho).1])
  rw [hsame]
  refine kont mem' hkept (fun o ho => by rw [hres o (hout o ho).1, ← henv]; exact (hout o ho).2)
    (fun x o f n hl i hi => ?_)
  have hasm : AsmOk μ cd Lb (wcallEnv (args ++ [ρ, δ])) body (some (.base (k + 1) δ)) := hbase
  have := land_bytes hasm hE hl i hi
  rwa [henv] at this

/-! ### A call -/

/-- One slot of a function at a call, for parameter `j`: the literal `r` for
    the return address, the parameter after the arguments; the literal `d`
    for the address to write at, the one after that; or exactly the node
    `args` names for argument `j`. -/
def slotOk (μ : Nat) (c : Ctx) (args : List Nat) (r d j : Nat) (t : Tag) : Bool :=
  if j = args.length then decide (t = .lit r)
  else if j = args.length + 1 then decide (t = .lit d)
  else decide (j < args.length) && exactIs μ c t (nth args j)

/-- The function's slots at a call, from the top: each is exactly the node
    `args` names for the argument the slot is for, or the literal `r` for
    the return address, or the literal `d` for the address to write at.
    The tags under the slots, if they are so. -/
def frameOk (μ : Nat) (c : Ctx) (args : List Nat) (r d : Nat) : List Nat → List Tag → Option (List Tag)
  | [], ts => some ts
  | j :: ins, t :: ts => if slotOk μ c args r d j t = true then frameOk μ c args r d ins ts else none
  | _ :: _, [] => none

/-- Result nodes `res`: node `res[i]` is result `outs[i]` of function `f` on `args`. -/
def resultsOk (c : Ctx) (f : Nat) (args : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | n :: res, o :: outs =>
    (match c.node n with
      | some (.call f' args' [] (.word j)) => decide (f' = f) && decide (args' = args) && decide (j = o) && allBelowB n args
      | _ => false) && resultsOk c f args res outs
  | _, _ => false

/-- What is remembered of the stretches a function may write, after a call
    of it: a write that is no longer known over each. Nothing is found
    there, and what it reaches hides the writes made before the call,
    which the function may have written over. -/
def gone : Region → List Seg
  | [] => []
  | p :: R => ⟨.gone p.1, p.2, .lit 0, 0⟩ :: gone R

/-- What a function left in memory, as whoever called it remembers it:
    each write is at a literal offset and of a `wcall` node, a result of
    function `f` on `args`, and the function's own writes `E`, read with
    `asm` told, find every byte of it as that byte of the node `next`
    names for the result. -/
def landOk (c : Ctx) (f : Nat) (args : List Nat) (asm : Option Given) (E : List Seg) (next : List Nat) :
    List Seg → Bool
  | [] => true
  | w :: ws =>
    (match w.place, w.tag with
      | .lit o, .is n =>
        match c.node n with
        | some (.call f' args' [] (.word j)) =>
          decide (f' = f) && decide (args' = args) && allBelowB n args && decide (j < next.length) &&
            decide (0 < w.len) && landed asm E (nth next j) o w.start w.len
        | _ => false
      | _, _ => false) && landOk c f args asm E next ws

/-- A call of function `f`: state `a` is at a JUMP to its entry `e`, a
    JUMPDEST, with the function's slots on top, the arguments exactly the
    nodes `args`, the return address the literal `r`, a JUMPDEST and a
    word, and the address to write at, if the function takes one, the
    literal `d`, within the bounds `lo` and `hi` the function asks.
    State `b` is at `r` with the results in their slots, each the `wcall`
    node `res` names, over the tags that lay under the function's slots.
    Of memory it remembers what `a` does, under a write no longer known
    over each stretch the function may write, `R` and `P` past `d`; and
    over those the writes `land`, what the function left there
    (`landOk`). -/
def callOk (μ : Nat) (c : Ctx) (f : Nat) (args ins outs res : List Nat) (e r : Nat) (R : Region) (P : Span)
    (d lo hi : Nat) (E : List Seg) (next : List Nat) (land : List Seg) (a b : CState) : Bool :=
  match c.instr a.pc, a.tags with
  | some (.jump, _), .lit e' :: ts =>
    match frameOk μ c args r d ins ts with
    | some rest =>
      decide (e' = e) && c.dest e && c.dest r && decide (r < W) && decide (lo ≤ d) && decide (d < hi) && decide (d < W) &&
        P.all (fun p => decide (p.1 = args.length + 1)) && resultsOk c f args res outs &&
        landOk c f args (some (.base (args.length + 1) d)) E next land &&
        decide (b = ⟨r, res.map Tag.is ++ rest, land ++ (gone (spanAt { word := fun _ => d, arr := fun _ => [] } P ++ R) ++ a.mem)⟩)
    | none => false
  | _, _ => false

theorem inRegion_cons {p : Nat × Nat} {R : Region} {k : Nat} :
    inRegion (p :: R) k ↔ (p.1 ≤ k ∧ k < p.1 + p.2) ∨ inRegion R k := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact Or.inl h
    · exact Or.inr ⟨q, hq', h⟩
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨p, List.mem_cons_self, h⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- A word found under the writes no longer known is found without them,
    and none of its bytes lies in the region. -/
theorem wordTag_gone (asm : Option Given) (ws : List Seg) : ∀ (R : Region) (o : Nat) (t : Tag),
    wordTag asm (gone R ++ ws) o = some t → wordTag asm ws o = some t ∧ ∀ j, j < 32 → ¬ inRegion R (o + j)
  | [], o, t, h => ⟨h, fun j _ ⟨_, hp, _⟩ => by cases hp⟩
  | p :: R, o, t, h => by
      simp only [gone, List.cons_append, wordTag, Place.reach] at h
      split at h
      · rename_i hout
        obtain ⟨hw, hno⟩ := wordTag_gone asm ws R o t h
        refine ⟨hw, fun j hj hin => ?_⟩
        rcases inRegion_cons.mp hin with ⟨h1, h2⟩ | hin'
        · omega
        · exact hno j hj hin'
      · cases h

theorem byteTag_gone (asm : Option Given) (ws : List Seg) : ∀ (R : Region) (k : Nat) (x : Tag × Nat),
    byteTag asm (gone R ++ ws) k = some x → byteTag asm ws k = some x ∧ ¬ inRegion R k
  | [], k, x, h => ⟨h, fun ⟨_, hp, _⟩ => by cases hp⟩
  | p :: R, k, x, h => by
      simp only [gone, List.cons_append, byteTag, Place.reach] at h
      split at h
      · cases h
      · rename_i hout
        obtain ⟨hb, hno⟩ := byteTag_gone asm ws R k x h
        refine ⟨hb, fun hin => ?_⟩
        rcases inRegion_cons.mp hin with ⟨h1, h2⟩ | hin'
        · exact hout ⟨h1, h2⟩
        · exact hno hin'

/-- What was remembered of memory holds after a function wrote in its
    region, under a write no longer known over each stretch of it. -/
theorem memOk_gone {cd : Call} {L : Loops} {env : Env} {g : List Node} {ws : List Seg} {R : Region}
    {mem mem' : Nat → Nat} (hk : Kept R mem mem') (h : MemOk μ cd L env g ws mem) :
    MemOk μ cd L env g (gone R ++ ws) mem' := by
  intro asm ha
  obtain ⟨hW, hB⟩ := h asm ha
  constructor
  · intro o t ht
    obtain ⟨hw, hno⟩ := wordTag_gone asm ws R o t ht
    rw [loadWord_congr (f := mem') (g := mem) (fun j hj => hk (o + j) (hno j hj))]
    exact hW o t hw
  · intro k t i ht
    obtain ⟨hb, hno⟩ := byteTag_gone asm ws R k (t, i) ht
    rw [hk k hno]
    exact hB k t i hb

/-- What a function left in memory is remembered as writes at literal
    offsets, each of a result of the call. -/
theorem memOk_land {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {f : Nat} {args next : List Nat} {asm : Option Given} {E : List Seg} {mem : Nat → Nat} {val : Nat → Nat}
    (hval : ∀ j, j < next.length → nth (L.wcalled f (args.map (den μ cd L env g))) j = val (nth next j))
    (hE : ∀ x o s n, landed asm E x o s n = true → ∀ i, i < n →
      val x < W ∧ mem (o + i) % 256 = (bytesOf 32 (val x)).getD (s + i) 0) :
    ∀ (land ws : List Seg), landOk c f args asm E next land = true → MemOk μ cd L env g ws mem →
      MemOk μ cd L env g (land ++ ws) mem
  | [], _, _, h => h
  | w :: land, ws, hl, h => by
      simp only [landOk, Bool.and_eq_true] at hl
      obtain ⟨hw, hrest⟩ := hl
      have ih := memOk_land hc hval hE land ws hrest h
      obtain ⟨place, len, tag, start⟩ := w
      simp only at hw
      split at hw
      · rename_i _ _ o n
        split at hw
        · rename_i f' args' j hnode
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hbelow⟩, hj⟩, hpos⟩, hland⟩ := hw
          have hv : den μ cd L env g n = val (nth next j) := by
            rw [den_wcall μ cd L env g (ctx_node hc hnode) (allBelowB_sound _ hbelow)]
            exact hval j hj
          have hlt : den μ cd L env g n < W := by
            rw [hv]
            exact (hE _ o start len hland 0 hpos).1
          intro asm' ha'
          refine holds_here (w := ⟨.lit o, len, .is n, start⟩) (a := o) (v := den μ cd L env g n) rfl ⟨rfl, hlt⟩
            (fun k h1 h2 => ?_) (fun _ _ => rfl) (fun _ _ => hlt) (ih asm' ha')
          have h2' : k < o + len := h2
          have := (hE _ o start len hland (k - o) (by omega)).2
          rw [hv]
          rwa [show o + (k - o) = k by omega] at this
        · cases hw
      · cases hw

theorem rel_append {α β : Type} {R : α → β → Prop} : ∀ (as : List α) (vs : List β) {bs : List α} {ws : List β},
    Rel R as vs → Rel R bs ws → Rel R (as ++ bs) (vs ++ ws)
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ => by simp [Rel] at h
  | _ :: _, [], _, _, h, _ => by simp [Rel] at h
  | _ :: as, _ :: vs, _, _, h, h' => ⟨h.1, rel_append as vs h.2 h'⟩

theorem frame_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {args : List Nat} {r d : Nat} (hr : r < W) (hd : d < W) :
    ∀ (ins : List Nat) (ts rest : List Tag) (st : List Nat), frameOk μ c args r d ins ts = some rest →
      Rel (TagOk μ cd L env g) ts st →
      ∃ below, st = ins.map (nth (args.map (den μ cd L env g) ++ [r, d])) ++ below ∧
        (∀ j, j ∈ ins → nth (args.map (den μ cd L env g) ++ [r, d]) j < W) ∧ Rel (TagOk μ cd L env g) rest below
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
        obtain ⟨below, rfl, hw, hbelow⟩ := frame_sound hc hr hd ins ts rest st' h hrest
        have hval : v = nth (args.map (den μ cd L env g) ++ [r, d]) j ∧ v < W := by
          unfold slotOk at hslot
          split at hslot
          · rename_i hj
            have ht : t = .lit r := by simpa using hslot
            subst ht hj
            have hv' : v = r := hv
            have := nth_ret (args.map (den μ cd L env g)) r d
            rw [List.length_map] at this
            exact ⟨by rw [this]; exact hv', hv' ▸ hr⟩
          · split at hslot
            · rename_i _ hj
              have ht : t = .lit d := by simpa using hslot
              subst ht hj
              have hv' : v = d := hv
              have := nth_base (args.map (den μ cd L env g)) r d
              rw [List.length_map] at this
              exact ⟨by rw [this]; exact hv', hv' ▸ hd⟩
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
      (∀ o, o ∈ outs → nth (L.wcalled f (args.map (den μ cd L env g))) o < W) →
      Rel (TagOk μ cd L env g) (res.map Tag.is) (outs.map (nth (L.wcalled f (args.map (den μ cd L env g)))))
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

/-- Stretches past one parameter, where that parameter is `d`. -/
theorem spanAt_const (env : Env) {j d : Nat} (hd : env j = d) : ∀ (P : Span),
    P.all (fun p => decide (p.1 = j)) = true → spanAt env P = spanAt { word := fun _ => d, arr := fun _ => [] } P
  | [], _ => rfl
  | p :: P, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [spanAt]
      rw [h.1, hd, spanAt_const env hd P h.2]

/-- The rule for a call, for whatever lets the JUMP to the function go
    back, and the function's own steps. -/
theorem call_core [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} {Lb : Loops} {body : List Node} {next : List Nat}
    {f e r d lo hi : Nat} {args ins outs res : List Nat} {R : Region} {P : Span} {E land : List Seg} {a b : CState}
    (hfn : FnCode μ cd c.code Lb body next args.length e ins outs R P lo hi E)
    (hL : ∀ xs, L.wcalled f xs = wapplied μ cd Lb body next xs)
    (h : callOk μ c f args ins outs res e r R P d lo hi E next land a b = true)
    (hQf : BackIn cd c.code (spanAt { word := fun _ => d, arr := fun _ => [] } P ++ R) Q)
    (hjump : ∀ m m', step cd c.code m = .next m' → m'.mem = m.mem → Q m' → Q m)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kont : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m := by
  obtain ⟨apc, atags, amem⟩ := a
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hm
  simp only at hpc hst hmem
  subst hpc
  unfold callOk at h
  split at h
  · rename_i len e' ts hi' htags
    simp only at htags
    subst htags
    split at h
    · rename_i rest hframe
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hde⟩, hdr⟩, hr⟩, hlo⟩, hlt⟩, hd⟩, hP⟩, hres⟩, hland⟩, rfl⟩ := h
      obtain ⟨st', rfl, hst'⟩ := rel_lit hst
      obtain ⟨below, rfl, hw, hbelow⟩ := frame_sound hc hr hd ins ts rest st' hframe hst'
      have hbase : wcallEnv (args.map (den μ cd L env g) ++ [r, d]) (args.length + 1) = d := by
        have := nth_base (args.map (den μ cd L env g)) r d
        rwa [List.length_map] at this
      have hspan := spanAt_const (wcallEnv (args.map (den μ cd L env g) ++ [r, d])) hbase P hP
      -- The JUMP to the entry, then the function, then the state after the call.
      refine hjump _ ⟨e', ins.map (nth (args.map (den μ cd L env g) ++ [r, d])) ++ below, mem⟩ ?_ rfl ?_
      · simp [step, instr_decode hc hi', execI, dest_sound hc hde]
      · refine hfn (args.map (den μ cd L env g)) (by simp) r (dest_sound hc hdr) d hlo hlt hw below mem Q
          (by rw [hspan]; exact hQf) (fun mem' hkept hout hbytes => ?_)
        rw [hspan] at hkept
        refine kont _ ⟨rfl, ?_, ?_⟩
        · rw [← hL]
          exact rel_append _ _ (results_rel hc res outs hres (fun o ho => by rw [hL]; exact hout o ho)) hbelow
        · refine memOk_land hc (val := den μ cd Lb (wcallEnv (args.map (den μ cd L env g))) body)
            (fun j hj => ?_) (fun x o s n hl i hi => ?_) land _ hland (memOk_gone hkept hmem)
          · rw [hL]
            unfold wapplied
            exact nth_map _ next j (nth next j) (nth?_at next j hj)
          · exact hbytes x o s n hl i hi
    · cases h
  · cases h

/-- CALL. From a state at a call of a function whose code is as `FnCode`
    says, and which the kernel's nodes mean as that body applied: what
    holds from the state after the call holds from here. The caller's
    memory is what it was, but in the region the function may write. -/
theorem call_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {Lb : Loops} {body : List Node} {next : List Nat}
    {f e r d lo hi : Nat} {args ins outs res : List Nat} {R : Region} {P : Span} {E land : List Seg} {a b : CState}
    (hfn : FnCode μ cd c.code Lb body next args.length e ins outs R P lo hi E)
    (hL : ∀ xs, L.wcalled f xs = wapplied μ cd Lb body next xs)
    (h : callOk μ c f args ins outs res e r R P d lo hi E next land a b = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kont : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m :=
  call_core hc hfn hL h (hQ.within _) (fun m m' hs _ q => hQ m m' hs q) hm kont

/-- CALL, in a function: the region the function called may write lies in
    the caller's own, at literal offsets. -/
theorem call_in [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Rc : Region} {Q : Machine → Prop} (hQ : BackIn cd c.code Rc Q)
    {Lb : Loops} {body : List Node} {next : List Nat}
    {f e r d lo hi : Nat} {args ins outs res : List Nat} {R : Region} {P : Span} {E land : List Seg} {a b : CState}
    (hfn : FnCode μ cd c.code Lb body next args.length e ins outs R P lo hi E)
    (hL : ∀ xs, L.wcalled f xs = wapplied μ cd Lb body next xs)
    (h : callOk μ c f args ins outs res e r R P d lo hi E next land a b = true)
    (hsub : regionSub (spanAt { word := fun _ => d, arr := fun _ => [] } P ++ R) Rc = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (kont : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m :=
  call_core hc hfn hL h (hQ.mono hsub)
    (fun m m' hs hmem q => hQ m m' hs (Kept.same (fun k => by rw [hmem])) q) hm kont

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

/-- UNDER, in a region. -/
theorem under_in {cd : Call} {L : Loops} {env : Env} {g : List Node} {code : List Nat} {R : Region}
    {Q : Machine → Prop} (hQ : BackIn cd code R Q) {n : Nat} {a top b after : CState}
    (h : underOk n a top b after = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (hin : ∀ (Q' : Machine → Prop), BackIn cd code R Q' → ∀ m0, StateOk μ cd L env g top m0 →
      (∀ m1, StateOk μ cd L env g b m1 → Q' m1) → Q' m0)
    (kont : ∀ m', StateOk μ cd L env g after m' → Q m') : Q m := by
  simp only [underOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hm
  obtain ⟨s1, s2, rfl, h1, h2⟩ := rel_split n a.tags st hst
  refine hin (fun m => Q (m.under s2)) (backIn_under hQ s2) ⟨mpc, s1, mem⟩ ⟨hpc, h1, hmem⟩ (fun m1 hm1 => ?_)
  obtain ⟨m1pc, st1, mem1⟩ := m1
  obtain ⟨hpc1, hst1, hmem1⟩ := hm1
  exact kont _ ⟨hpc1, rel_append _ _ hst1 h2, hmem1⟩

/-! ### A body by its nodes

What body `b` of a kernel computes, stated with the body's nodes and next
values as they are named, and not as the parts of the body found: a
generated file's types then match as written, and Lean's elaborator does
not unfold a body of a thousand nodes to compare it with itself. -/

theorem calledOf_body (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies f = some (.plain nodes next)) (args : List Nat) :
    (loopsOf μ cd bodies).wcalled f args = wapplied μ cd (loopsBelow μ cd bodies f) nodes next args :=
  calledOf_at μ cd h args

theorem calledBelow_body (μ : Nat) (cd : Call) {bodies : List Body} {f : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies f = some (.plain nodes next)) (n : Nat) (hf : f < n) (args : List Nat) :
    (loopsBelow μ cd bodies n).wcalled f args = wapplied μ cd (loopsBelow μ cd bodies f) nodes next args :=
  calledBelow_at μ cd h n hf args

theorem turnedOf_body (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies b = some (.plain nodes next)) {size : Nat} (hs : next.length = size) (r : Nat) (σ : List Nat) :
    (loopsOf μ cd bodies).wturned b r σ = wturns μ cd (loopsBelow μ cd bodies b) nodes next size r σ := by
  subst hs
  exact loopsOf_at μ cd h r σ

theorem turnedBelow_body (μ : Nat) (cd : Call) {bodies : List Body} {b : Nat} {nodes : List Node} {next : List Nat}
    (h : bodyAt bodies b = some (.plain nodes next)) {size : Nat} (hs : next.length = size) (n : Nat) (hb : b < n)
    (r : Nat) (σ : List Nat) :
    (loopsBelow μ cd bodies n).wturned b r σ = wturns μ cd (loopsBelow μ cd bodies b) nodes next size r σ := by
  subst hs
  exact loopsBelow_at μ cd h n hb r σ

end Adder.Kernel
