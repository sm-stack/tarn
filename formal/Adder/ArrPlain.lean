/-
The kernel of a `do` function that keeps arrays computes the function:
`arr_plain`, of `Ap.kernel` and `Ap.run` (`DoArr.lean`).

The proof follows the nodes in the order they are evaluated: after each
run of nodes every variable's node has the variable's value (`Tied`,
`ATied`), and an array's node has the array's entries, fewer than 2^256.
A `for` is the kernel's loop turn by turn (`loop_runs`), and fails where a
turn does; a function is the kernel's body applied (`KnownAt`). What a
side of an `if` asks is asked under the tests around it: it fails only
where each test is as its side says (`gcomp_ok`, `ap_quiet`).

What it does not do: say anything of a body the compiler refused
(`Ap.checked`), or of the code: that is the checker's.
-/
import Adder.DoArr

namespace Adder

section
variable {μ : Nat} {cd : Call} {L : Kernel.Loops} {env : Kernel.Env}

local notation "ev" => Kernel.evalFrom μ cd L env

/-! ### Nodes one after another -/

theorem evalFrom_append : ∀ (ns ms : List Kernel.Node) (V : List Nat) (A : List (List Nat)),
    ev (ns ++ ms) V A = ev ms (ev ns V A).1 (ev ns V A).2
  | [], _, _, _ => rfl
  | n :: ns, ms, V, A => by
      simp only [List.cons_append, Kernel.evalFrom]
      exact evalFrom_append ns ms _ _

theorem evalFrom_len : ∀ (ns : List Kernel.Node) (V : List Nat) (A : List (List Nat)),
    (ev ns V A).1.length = V.length + ns.length
  | [], _, _ => rfl
  | n :: ns, V, A => by
      rw [Kernel.evalFrom, evalFrom_len ns]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem evalFrom_alen (ns : List Kernel.Node) {V : List Nat} {A : List (List Nat)} (hl : V.length = A.length) :
    (ev ns V A).2.length = V.length + ns.length := by
  rw [← Kernel.evalFrom_length μ cd L env ns V A hl, evalFrom_len]

theorem nth_snoc (l : List Nat) (x : Nat) : nth (l ++ [x]) l.length = x := by
  have := nth_append_right l [x] 0
  rwa [Nat.add_zero] at this

theorem ev_snoc (ns : List Kernel.Node) (nd : Kernel.Node) (V : List Nat) (A : List (List Nat)) :
    ev (ns ++ [nd]) V A =
      ((ev ns V A).1 ++ [(Kernel.evalNode μ cd L env (ev ns V A).1 (ev ns V A).2 nd).1],
        (ev ns V A).2 ++ [(Kernel.evalNode μ cd L env (ev ns V A).1 (ev ns V A).2 nd).2]) := by
  rw [evalFrom_append]; rfl

/-- Node `i` is there and its word is `v`. -/
def Has (V : List Nat) (i v : Nat) : Prop := i < V.length ∧ nth V i = v

theorem Has.ev {V : List Nat} {A : List (List Nat)} {i v : Nat} (h : Has V i v) (ns : List Kernel.Node) :
    Has (ev ns V A).1 i v :=
  ⟨by rw [evalFrom_len]; exact Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _),
    (Kernel.evalFrom_prefix μ cd L env ns V A i h.1).trans h.2⟩

/-- The last of some nodes: it is there, and its word is what it computes
    from those before it. -/
theorem last_ok (pre : List Kernel.Node) (nd : Kernel.Node) (V : List Nat) (A : List (List Nat)) {at_ v : Nat}
    (hat : at_ = V.length + pre.length)
    (hv : (Kernel.evalNode μ cd L env (ev pre V A).1 (ev pre V A).2 nd).1 = v) :
    Has (ev (pre ++ [nd]) V A).1 at_ v := by
  have hl : (ev pre V A).1.length = at_ := by rw [evalFrom_len, hat]
  rw [ev_snoc]
  refine ⟨by rw [List.length_append, List.length_singleton, hl]; exact Nat.lt_succ_self _, ?_⟩
  rw [← hl, nth_snoc]
  exact hv

/-- What a word's node is to its value. -/
def WR (V : List Nat) (_k v i : Nat) : Prop := Has V i v

theorem tied_grow {V V' : List Nat} {cv ci : Trie Nat} (h : Tied (WR V) cv ci)
    (hp : ∀ i v, Has V i v → Has V' i v) : Tied (WR V') cv ci := by
  intro k
  have hk := h k
  cases hv : cv.get k <;> cases hi : ci.get k <;> rw [hv, hi] at hk
  · trivial
  · exact hk
  · exact hk
  · exact hp _ _ hk

theorem Tied.ev {V : List Nat} {A : List (List Nat)} {cv ci : Trie Nat} (h : Tied (WR V) cv ci)
    (ns : List Kernel.Node) : Tied (WR (ev ns V A).1) cv ci :=
  tied_grow h fun _ _ hh => hh.ev ns

/-! ### An expression -/

mutual
theorem ecomp_ok {sz r : Nat} (hsz : env.word sz = r) :
    ∀ (e : E) (V : List Nat) (A : List (List Nat)) (ctx ci : Trie Nat),
      V.length = A.length → Tied (WR V) ctx ci → (ecomp e ci sz V.length).ok = true →
      Has (ev (ecomp e ci sz V.length).nodes V A).1 (ecomp e ci sz V.length).at_ (e.den μ cd ctx r)
  | .var k, V, A, ctx, ci, hl, ht, hok => by
      have hk := ht k
      simp only [ecomp, E.den] at hok ⊢
      cases hv : ctx.get k <;> cases hi : ci.get k <;> rw [hv, hi] at hk
      · exact last_ok [] _ V A rfl rfl
      · exact hk.elim
      · exact hk.elim
      · exact hk
  | .arg o, V, A, ctx, ci, hl, ht, hok => last_ok [] _ V A rfl rfl
  | .num c, V, A, ctx, ci, hl, ht, hok => last_ok [] _ V A rfl rfl
  | .size, V, A, ctx, ci, hl, ht, hok => last_ok [] _ V A rfl rfl
  | .value, V, A, ctx, ci, hl, ht, hok => last_ok [] _ V A rfl rfl
  | .turns, V, A, ctx, ci, hl, ht, hok => last_ok [] _ V A rfl hsz
  | .op1 o a, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok
      refine last_ok _ _ V A rfl ?_
      simp only [Kernel.evalNode, List.map, E.den, un_eval, ha.2]
  | .read a, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok
      refine last_ok _ _ V A rfl ?_
      simp only [Kernel.evalNode, E.den, ha.2]
  | .hash1 a, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok
      refine last_ok _ _ V A rfl ?_
      simp only [Kernel.evalNode, List.map, E.den, keccak, ha.2]
  | .op2 o a b, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp, Bool.and_eq_true] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok.1
      have hb := ecomp_ok hsz b (ev (ecomp a ci sz V.length).nodes V A).1 (ev (ecomp a ci sz V.length).nodes V A).2
        ctx ci (Kernel.evalFrom_length μ cd L env _ V A hl) (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hb
      rw [← List.append_assoc]
      refine last_ok _ _ V A (by rw [List.length_append, Nat.add_assoc]) ?_
      rw [evalFrom_append]
      simp only [Kernel.evalNode, List.map, E.den, bin_eval, hb.2, (ha.ev _).2]
  | .hash2 a b, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp, Bool.and_eq_true] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok.1
      have hb := ecomp_ok hsz b (ev (ecomp a ci sz V.length).nodes V A).1 (ev (ecomp a ci sz V.length).nodes V A).2
        ctx ci (Kernel.evalFrom_length μ cd L env _ V A hl) (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hb
      rw [← List.append_assoc]
      refine last_ok _ _ V A (by rw [List.length_append, Nat.add_assoc]) ?_
      rw [evalFrom_append]
      simp only [Kernel.evalNode, List.map, E.den, keccak, hb.2, (ha.ev _).2]
  | .op3 o a b c, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp, Bool.and_eq_true] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok.1.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp a ci sz V.length).nodes V A hl
      have hb := ecomp_ok hsz b _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.1.2)
      rw [evalFrom_len] at hb
      have hl2 := Kernel.evalFrom_length μ cd L env (ecomp b ci sz (V.length + (ecomp a ci sz V.length).nodes.length)).nodes _ _ hl1
      have hc := ecomp_ok hsz c _ _ ctx ci hl2 ((ht.ev _).ev _) (by rw [evalFrom_len, evalFrom_len]; exact hok.2)
      rw [evalFrom_len, evalFrom_len] at hc
      rw [← List.append_assoc, ← List.append_assoc]
      refine last_ok _ _ V A (by simp only [List.length_append]; omega) ?_
      rw [evalFrom_append, evalFrom_append]
      simp only [Kernel.evalNode, List.map, E.den, ter_eval, hc.2, (hb.ev _).2, ((ha.ev _).ev _).2]
  | .ite c x y, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp, Bool.and_eq_true] at hok ⊢
      have ha := ecomp_ok hsz c V A ctx ci hl ht hok.1.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp c ci sz V.length).nodes V A hl
      have hb := ecomp_ok hsz x _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.1.2)
      rw [evalFrom_len] at hb
      have hl2 := Kernel.evalFrom_length μ cd L env (ecomp x ci sz (V.length + (ecomp c ci sz V.length).nodes.length)).nodes _ _ hl1
      have hc := ecomp_ok hsz y _ _ ctx ci hl2 ((ht.ev _).ev _) (by rw [evalFrom_len, evalFrom_len]; exact hok.2)
      rw [evalFrom_len, evalFrom_len] at hc
      rw [← List.append_assoc, ← List.append_assoc]
      refine last_ok _ _ V A (by simp only [List.length_append]; omega) ?_
      rw [evalFrom_append, evalFrom_append]
      simp only [Kernel.evalNode, E.den, choose, hc.2, (hb.ev _).2, ((ha.ev _).ev _).2]
  | .fadd _ _ _ _, _, _, _, _, _, _, hok | .fmul _ _ _ _, _, _, _, _, _, _, hok | .fneg _ _, _, _, _, _, _, _, hok
  | .felt _, _, _, _, _, _, _, hok | .pick _, _, _, _, _, _, _, hok
  | .more _ _, _, _, _, _, _, _, hok | .last, _, _, _, _, _, _, hok => by simp [ecomp] at hok
  | .hashOf parts cuts, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomp] at hok ⊢
      have hp := ecomps_ok hsz parts V A ctx ci hl ht hok
      refine last_ok _ _ V A rfl ?_
      simp only [Kernel.evalNode, E.den, hp]
termination_by structural e => e

/-- The same for the words of a `hashOf`: their nodes have their values. -/
theorem ecomps_ok {sz r : Nat} (hsz : env.word sz = r) :
    ∀ (e : E) (V : List Nat) (A : List (List Nat)) (ctx ci : Trie Nat),
      V.length = A.length → Tied (WR V) ctx ci → (ecomps e ci sz V.length).1 = true →
      (ecomps e ci sz V.length).2.1.map (nth (ev (ecomps e ci sz V.length).2.2 V A).1) = e.dens μ cd ctx r
  | .more a rest, V, A, ctx, ci, hl, ht, hok => by
      simp only [ecomps, Bool.and_eq_true] at hok ⊢
      have ha := ecomp_ok hsz a V A ctx ci hl ht hok.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp a ci sz V.length).nodes V A hl
      have hr := ecomps_ok hsz rest _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hr
      rw [evalFrom_append]
      simp only [List.map, E.dens, hr, (ha.ev _).2]
  | .var _, _, _, _, _, _, _, _ | .arg _, _, _, _, _, _, _, _ | .num _, _, _, _, _, _, _, _
  | .op1 _ _, _, _, _, _, _, _, _ | .op2 _ _ _, _, _, _, _, _, _, _ | .op3 _ _ _ _, _, _, _, _, _, _, _
  | .fadd _ _ _ _, _, _, _, _, _, _, _ | .fmul _ _ _ _, _, _, _, _, _, _, _ | .fneg _ _, _, _, _, _, _, _, _
  | .felt _, _, _, _, _, _, _, _ | .pick _, _, _, _, _, _, _, _ | .ite _ _ _, _, _, _, _, _, _, _
  | .read _, _, _, _, _, _, _, _ | .size, _, _, _, _, _, _, _ | .value, _, _, _, _, _, _, _
  | .turns, _, _, _, _, _, _, _ | .hash1 _, _, _, _, _, _, _, _ | .hash2 _ _, _, _, _, _, _, _, _
  | .hashOf _ _, _, _, _, _, _, _, _ | .last, _, _, _, _, _, _, _ => rfl
termination_by structural e => e
end

/-! ### Arrays: Lean's own are the kernel's lists -/

theorem toList_replicate (n v : Nat) : (Array.replicate n v).toList = List.replicate n v := by simp

theorem list_set_setAt : ∀ (l : List Nat) (i v : Nat), l.set i v = Kernel.setAt l i v
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, v => by simp [Kernel.setAt, list_set_setAt l i v]

theorem toList_set (a : Array Nat) (i v : Nat) : (a.set! i v).toList = Kernel.setAt a.toList i v := by
  rw [← list_set_setAt]
  simp [Array.set!, Array.setIfInBounds]
  split <;> simp_all [List.set_eq_of_length_le]

theorem size_set (a : Array Nat) (i v : Nat) : (a.set! i v).size = a.size := by
  show (a.set! i v).toList.length = a.toList.length
  rw [toList_set, Kernel.setAt_length]

theorem getD_nth : ∀ (l : List Nat) (i : Nat), l.getD i 0 = nth l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simpa [nth] using getD_nth l i

theorem get_nth (a : Array Nat) (i : Nat) : a[i]! = nth a.toList i := by
  rw [← getD_nth]
  cases a with
  | mk l => simp [List.getD_eq_getElem?_getD]

theorem bytes_mod : ∀ (l : List Nat), (∀ b, b ∈ l → b % 256 = b) → l.map (· % 256) = l
  | [], _ => rfl
  | b :: l, h => by
      simp only [List.map, h b (List.mem_cons_self), bytes_mod l fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem wordBytes_mod (e b : Nat) (h : b ∈ wordBytes e) : b % 256 = b := by
  simp only [wordBytes, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  exact Nat.mod_mod _ _

private theorem data_mod (cd : Call) : ∀ (n o b : Nat), b ∈ bytesAt cd.data o n → b % 256 = b
  | 0, _, _, h => by cases h
  | n+1, o, b, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.mod_mod _ _
    · exact data_mod cd n (o+1) b h

private theorem data_hash (cd : Call) (V : List Nat) (A : List (List Nat)) (i j : Nat) :
    cd.chain.hash ([Kernel.Part.data i j].flatMap (Kernel.partBytes cd V A)) % W =
      keccakBytes cd (dataBytes cd (nth V i) (nth V j)) := by
  unfold keccakBytes dataBytes
  rw [bytes_mod _ (data_mod cd _ _)]
  simp [Kernel.partBytes, W]

private theorem prefixed_hash (cd : Call) (V : List Nat) (A : List (List Nat)) (x i j : Nat) :
    cd.chain.hash ([Kernel.Part.word x 0 32, .data i j].flatMap (Kernel.partBytes cd V A)) % W =
      keccakBytes cd (wordBytes (nth V x) ++ dataBytes cd (nth V i) (nth V j)) := by
  unfold keccakBytes dataBytes
  rw [bytes_mod]
  · have len : (wordBytes (nth V x)).length = 32 := by simp [wordBytes]
    simp [Kernel.partBytes, W, List.take_of_length_le (Nat.le_of_eq len)]
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact wordBytes_mod _ _ h
    · exact data_mod cd _ _ b h

/-- What a hash takes of an array is what the kernel's part of it is. -/
theorem arrBytes_part (cd : Call) (V : List Nat) (A : List (List Nat)) (a : Array Nat) (x si ci w : Nat)
    (ha : Kernel.anth A x = a.toList) :
    cd.chain.hash ([Kernel.Part.arr x si ci w].flatMap (Kernel.partBytes cd V A)) % W =
      keccakBytes cd (arrBytes a (nth V si) (nth V ci) w) := by
  unfold keccakBytes arrBytes
  rw [bytes_mod]
  · simp [Kernel.partBytes, ha, W]
    rfl
  · intro b hb
    simp only [List.mem_flatMap, lowBytes] at hb
    obtain ⟨e, _, hb⟩ := hb
    exact wordBytes_mod e b (List.mem_of_mem_drop hb)

/-- What an array's node is to the array: its entries, fewer than 2^256. -/
def ATied (A : List (List Nat)) (ac : Trie (Array Nat)) (ai : Trie Nat) : Prop :=
  ∀ k i, ai.get k = some i → i < A.length ∧ Kernel.anth A i = (aval ac k).toList ∧ (aval ac k).size < W

theorem ATied.ev {V : List Nat} {A : List (List Nat)} {ac : Trie (Array Nat)} {ai : Trie Nat} (h : ATied A ac ai)
    (hl : V.length = A.length) (ns : List Kernel.Node) : ATied (ev ns V A).2 ac ai := fun k i hk => by
  obtain ⟨h1, h2, h3⟩ := h k i hk
  refine ⟨?_, (Kernel.evalFrom_aprefix μ cd L env ns V A i h1).trans h2, h3⟩
  rw [evalFrom_alen ns hl, hl]
  exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)

theorem ATied.put {A : List (List Nat)} {ac : Trie (Array Nat)} {ai : Trie Nat} (h : ATied A ac ai) (d : Nat)
    {a : Array Nat} {i : Nat} (hi : i < A.length) (ha : Kernel.anth A i = a.toList) (hs : a.size < W) :
    ATied A (ac.put (d + 1) d a) (ai.put (d + 1) d i) := fun k j hk => by
  by_cases hkd : k = d
  · subst hkd
    rw [Trie.get_put_same i _ _ _ (Nat.lt_succ_self _)] at hk
    have : i = j := Option.some.inj hk
    subst this
    have hv : aval (ac.put (k + 1) k a) k = a := by
      unfold aval; rw [Trie.get_put_same a _ _ _ (Nat.lt_succ_self _)]
    rw [hv]
    exact ⟨hi, ha, hs⟩
  · rw [Trie.get_put_other i _ _ _ _ hkd] at hk
    have hv : aval (ac.put (d + 1) d a) k = aval ac k := by
      unfold aval; rw [Trie.get_put_other a _ _ _ _ hkd]
    rw [hv]
    exact h k j hk

theorem alast_ok (pre : List Kernel.Node) (nd : Kernel.Node) {V : List Nat} {A : List (List Nat)} (hl : V.length = A.length)
    {at_ : Nat} (hat : at_ = V.length + pre.length) :
    at_ < (ev (pre ++ [nd]) V A).2.length ∧
      Kernel.anth (ev (pre ++ [nd]) V A).2 at_ = (Kernel.evalNode μ cd L env (ev pre V A).1 (ev pre V A).2 nd).2 := by
  have hl' : (ev pre V A).2.length = at_ := by rw [evalFrom_alen pre hl, hat]
  rw [ev_snoc]
  refine ⟨by rw [List.length_append, List.length_singleton, hl']; exact Nat.lt_succ_self _, ?_⟩
  rw [← hl', Kernel.anth_append_length]

/-- The nodes of what a body gives have its values. -/
def Outs (V : List Nat) (A : List (List Nat)) (ws as : List Nat) (wv : List Nat) (av : List (Array Nat)) : Prop :=
  ws.map (nth V) = wv ∧ as.map (Kernel.anth A) = av.map Array.toList ∧ (∀ i, i ∈ ws → i < V.length) ∧
    (∀ i, i ∈ as → i < A.length) ∧ ∀ x, x ∈ av → x.size < W

theorem Outs.ev {V : List Nat} {A : List (List Nat)} {ws as wv : List Nat} {av : List (Array Nat)}
    (h : Outs V A ws as wv av) (hl : V.length = A.length) (ns : List Kernel.Node) :
    Outs (ev ns V A).1 (ev ns V A).2 ws as wv av := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h5⟩
  · rw [← h1]
    exact List.map_congr_left fun i hi => Kernel.evalFrom_prefix μ cd L env ns V A i (h3 i hi)
  · rw [← h2]
    exact List.map_congr_left fun i hi => Kernel.evalFrom_aprefix μ cd L env ns V A i (h4 i hi)
  · intro i hi
    rw [evalFrom_len]
    exact Nat.lt_of_lt_of_le (h3 i hi) (Nat.le_add_right _ _)
  · intro i hi
    rw [evalFrom_alen ns hl, hl]
    exact Nat.lt_of_lt_of_le (h4 i hi) (Nat.le_add_right _ _)

theorem vcomp_ok {sz r : Nat} (hsz : env.word sz = r) :
    ∀ (vals : List Val) (V : List Nat) (A : List (List Nat)) (ctx ci : Trie Nat) (ac : Trie (Array Nat)) (ai : Trie Nat),
      V.length = A.length → Tied (WR V) ctx ci → ATied A ac ai → (vcomp vals ci ai sz V.length).ok = true →
      Outs (ev (vcomp vals ci ai sz V.length).nodes V A).1 (ev (vcomp vals ci ai sz V.length).nodes V A).2
        (vcomp vals ci ai sz V.length).ws (vcomp vals ci ai sz V.length).as (wds μ cd vals ctx r) (ads vals ac)
  | [], V, A, ctx, ci, ac, ai, hl, ht, hat, hok =>
    ⟨rfl, rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | .w e :: vs, V, A, ctx, ci, ac, ai, hl, ht, hat, hok => by
      simp only [vcomp, Bool.and_eq_true] at hok ⊢
      have he := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz e V A ctx ci hl ht hok.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp e ci sz V.length).nodes V A hl
      have hv := vcomp_ok hsz vs _ _ ctx ci ac ai hl1 (ht.ev _) (hat.ev hl _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hv
      rw [evalFrom_append]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hv
      refine ⟨?_, h2, ?_, h4, h5⟩
      · simp only [List.map, wds, h1, (he.ev _).2]
      · intro i hi
        cases List.mem_cons.1 hi with
        | inl h => rw [h]; exact (he.ev _).1
        | inr h => exact h3 i h
  | .a j :: vs, V, A, ctx, ci, ac, ai, hl, ht, hat, hok => by
      have hv := vcomp_ok hsz vs V A ctx ci ac ai hl ht hat
      simp only [vcomp] at hok ⊢
      cases hj : ai.get j with
      | none => simp [hj] at hok
      | some i =>
        simp only [hj] at hok ⊢
        obtain ⟨h1, h2, h3, h4, h5⟩ := hv hok
        obtain ⟨g1, g2, g3⟩ := (hat.ev (μ := μ) (cd := cd) (L := L) (env := env) hl (vcomp vs ci ai sz V.length).nodes) j i hj
        refine ⟨h1, ?_, h3, ?_, ?_⟩
        · simp only [List.map, ads, h2, g2]
        · intro x hx
          cases List.mem_cons.1 hx with
          | inl h => rw [h]; exact g1
          | inr h => exact h4 x h
        · intro x hx
          simp only [ads] at hx
          cases List.mem_cons.1 hx with
          | inl h => rw [h]; exact g3
          | inr h => exact h5 x h

/-- The `i` of a `for` is read where the turns left are no more than its
    count, a word. -/
def CntInv (cnt : Option Nat) (tp : Nat) (ctx : Trie Nat) (r : Nat) : Prop :=
  ∀ x, cnt = some x → x < tp ∧ r ≤ val ctx x ∧ val ctx x < W

theorem wcomp_ok {sz r : Nat} (hsz : env.word sz = r) (o : WOp) (cnt : Option Nat) (tp : Nat) (V : List Nat) (A : List (List Nat))
    (ctx ci : Trie Nat) (ac : Trie (Array Nat)) (ai : Trie Nat) (hl : V.length = A.length) (ht : Tied (WR V) ctx ci)
    (hat : ATied A ac ai) (hc : CntInv cnt tp ctx r) {B : Trie Nat} (hb : Inv B tp ctx) (hok : (wcomp B cnt ci ai sz V.length o).ok = true) :
    Has (ev (wcomp B cnt ci ai sz V.length o).nodes V A).1 (wcomp B cnt ci ai sz V.length o).at_ (o.den μ cd ctx ac r) := by
  cases o with
  | of e => exact ecomp_ok hsz e V A ctx ci hl ht hok
  | aget a i =>
    simp only [wcomp] at hok ⊢
    cases ha : ai.get a with
    | none => simp [ha] at hok
    | some x =>
      simp only [ha] at hok ⊢
      have hi := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz i V A ctx ci hl ht hok
      obtain ⟨_, g2, _⟩ := (hat.ev (μ := μ) (cd := cd) (L := L) (env := env) hl (ecomp i ci sz V.length).nodes) a x ha
      refine last_ok _ _ V A rfl ?_
      simp only [Kernel.evalNode, WOp.den, hi.2, g2, get_nth]
  | alen a =>
    simp only [wcomp] at hok ⊢
    cases ha : ai.get a with
    | none => simp [ha] at hok
    | some x =>
      simp only [ha] at hok ⊢
      obtain ⟨_, g2, g3⟩ := hat a x ha
      refine last_ok [] _ V A rfl ?_
      show (Kernel.anth A x).length % W = (aval ac a).size
      rw [g2]
      exact Nat.mod_eq_of_lt g3
  | least a b =>
    have he : ∀ x y, min x y = choose (wlt x y) x y := by
      intro x y
      by_cases h : x < y
      · simp [choose, wlt, h, Nat.min_eq_left (Nat.le_of_lt h)]
      · simp [choose, wlt, h, Nat.min_eq_right (Nat.le_of_not_lt h)]
    rw [WOp.den, he]
    exact ecomp_ok hsz (.ite (.op2 .lt a b) a b) V A ctx ci hl ht hok
  | pre p status data args =>
    simp only [wcomp] at hok ⊢
    have hp := ecomps_ok (μ := μ) (cd := cd) (L := L) hsz args V A ctx ci hl ht hok
    refine last_ok _ _ V A rfl ?_
    simp only [Kernel.evalNode, Kernel.input_parts, hp, WOp.den]
  | dhash b c pref =>
    cases pref with
    | none =>
      simp only [wcomp, Bool.and_eq_true] at hok ⊢
      have hb := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz b V A ctx ci hl ht hok.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp b ci sz V.length).nodes V A hl
      have hc := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz c _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hc
      rw [← List.append_assoc]
      refine last_ok _ _ V A (by rw [List.length_append, Nat.add_assoc]) ?_
      rw [evalFrom_append]
      show cd.chain.hash _ % W = _
      rw [data_hash, hc.2, (hb.ev _).2]
      rfl
    | some a =>
      simp only [wcomp, Bool.and_eq_true] at hok ⊢
      have ha := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz a V A ctx ci hl ht hok.1.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp a ci sz V.length).nodes V A hl
      have hb := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz b _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.1.2)
      rw [evalFrom_len] at hb
      have hl2 := Kernel.evalFrom_length μ cd L env (ecomp b ci sz (V.length + (ecomp a ci sz V.length).nodes.length)).nodes _ _ hl1
      have hc := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz c _ _ ctx ci hl2 ((ht.ev _).ev _)
        (by rw [evalFrom_len, evalFrom_len]; exact hok.2)
      rw [evalFrom_len, evalFrom_len] at hc
      rw [← List.append_assoc, ← List.append_assoc]
      refine last_ok _ _ V A (by simp only [List.length_append]; omega) ?_
      rw [evalFrom_append, evalFrom_append]
      show cd.chain.hash _ % W = _
      rw [prefixed_hash, hc.2, (hb.ev _).2, ((ha.ev _).ev _).2]
      rfl
  | ahash a s c w =>
    simp only [wcomp] at hok ⊢
    cases ha : ai.get a with
    | none => simp [ha] at hok
    | some x =>
      simp only [ha, Bool.and_eq_true] at hok ⊢
      have hs := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz s V A ctx ci hl ht hok.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp s ci sz V.length).nodes V A hl
      have hcc := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz c _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hcc
      obtain ⟨_, g2, _⟩ := ((hat.ev (μ := μ) (cd := cd) (L := L) (env := env) hl (ecomp s ci sz V.length).nodes).ev
        (μ := μ) (cd := cd) (L := L) (env := env) hl1
        (ecomp c ci sz (V.length + (ecomp s ci sz V.length).nodes.length)).nodes) a x ha
      rw [← List.append_assoc]
      refine last_ok _ _ V A (by rw [List.length_append, Nat.add_assoc]) ?_
      rw [evalFrom_append]
      show cd.chain.hash _ % W = _
      rw [arrBytes_part cd _ _ (aval ac a) x _ _ w g2, hcc.2, (hs.ev _).2]
      rfl
  | nat o a b =>
    simp only [wcomp, Bool.and_eq_true] at hok ⊢
    rw [WOp.den, ← (natE_den μ cd r hb (fs := []) (by simp [FactsOk]) o false a b hok.1).1]
    exact ecomp_ok hsz _ V A ctx ci hl ht hok.2
  | idx x =>
    simp only [wcomp] at hok ⊢
    have hk := ht x
    cases hi : ci.get x with
    | none => simp [hi] at hok
    | some i =>
      simp only [hi, decide_eq_true_eq] at hok ⊢
      rw [hi] at hk
      cases hv : ctx.get x with
      | none => rw [hv] at hk; exact hk.elim
      | some v =>
        rw [hv] at hk
        obtain ⟨_, h2, h3⟩ := hc x hok
        have hval : val ctx x = v := by unfold val; rw [hv]
        rw [hval] at h2 h3
        refine last_ok [.wvar sz] _ V A rfl ?_
        show Op.sub.eval [nth (V ++ [env.word sz]) i, nth (V ++ [env.word sz]) V.length] = val ctx x - r
        rw [nth_snoc, nth_append_left _ _ _ hk.1, hk.2, hsz, hval, ← bin_eval]
        exact wsub_exact h3 h2

theorem acomp_ok {sz r : Nat} (hsz : env.word sz = r) (o : AOp) (top : Bool) (B : Trie Nat) (tp : Nat) (V : List Nat)
    (A : List (List Nat)) (ctx ci : Trie Nat) (ac : Trie (Array Nat)) (ai : Trie Nat) (hl : V.length = A.length)
    (ht : Tied (WR V) ctx ci) (hat : ATied A ac ai) (hb : Inv B tp ctx) (hok : (acomp top B ci ai sz V.length o).ok = true) :
    (acomp top B ci ai sz V.length o).at_ < (ev (acomp top B ci ai sz V.length o).nodes V A).2.length ∧
      Kernel.anth (ev (acomp top B ci ai sz V.length o).nodes V A).2 (acomp top B ci ai sz V.length o).at_ =
        (o.den μ cd ctx ac r).toList ∧ (o.den μ cd ctx ac r).size < W := by
  cases o with
  | alit table =>
    simp only [acomp, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    have h := alast_ok (μ := μ) (cd := cd) (L := L) (env := env)
      [] (.alit table) hl (at_ := V.length) rfl
    rw [List.nil_append] at h
    refine ⟨h.1, ?_, ?_⟩
    · rw [h.2]
      simp [Kernel.evalNode, AOp.den]
    · simpa [AOp.den] using Nat.lt_trans hok.1 (show 2^32 < W from by decide)
  | anew m v =>
    simp only [acomp, Bool.and_eq_true] at hok ⊢
    have hm := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz m V A ctx ci hl ht hok.1.2
    have hl1 := Kernel.evalFrom_length μ cd L env (ecomp m ci sz V.length).nodes V A hl
    have hv := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz v _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
    rw [evalFrom_len] at hv
    have hlt : m.den μ cd ctx r < W := by
      have hbel := hok.1.1
      unfold hiBelow at hbel
      cases hh : m.hi B with
      | none => simp [hh] at hbel
      | some h =>
        simp only [hh, decide_eq_true_eq] at hbel
        exact Nat.lt_of_le_of_lt (hi_sound μ cd r hb m h hh) hbel
    rw [← List.append_assoc]
    have := alast_ok (μ := μ) (cd := cd) (L := L) (env := env)
      ((ecomp m ci sz V.length).nodes ++ (ecomp v ci sz (V.length + (ecomp m ci sz V.length).nodes.length)).nodes)
      (.anew (ecomp m ci sz V.length).at_ (ecomp v ci sz (V.length + (ecomp m ci sz V.length).nodes.length)).at_) hl
      (at_ := V.length + (ecomp m ci sz V.length).nodes.length + (ecomp v ci sz (V.length + (ecomp m ci sz V.length).nodes.length)).nodes.length)
      (by rw [List.length_append, Nat.add_assoc])
    refine ⟨this.1, ?_, ?_⟩
    · rw [this.2, evalFrom_append]
      simp only [Kernel.evalNode, AOp.den, toList_replicate, hv.2, (hm.ev _).2]
    · simpa [AOp.den] using hlt
  | aset a i v =>
    simp only [acomp] at hok ⊢
    cases ha : ai.get a with
    | none => simp [ha] at hok
    | some x =>
      simp only [ha, Bool.and_eq_true] at hok ⊢
      have hi := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz i V A ctx ci hl ht hok.1
      have hl1 := Kernel.evalFrom_length μ cd L env (ecomp i ci sz V.length).nodes V A hl
      have hv := ecomp_ok (μ := μ) (cd := cd) (L := L) hsz v _ _ ctx ci hl1 (ht.ev _) (by rw [evalFrom_len]; exact hok.2)
      rw [evalFrom_len] at hv
      obtain ⟨_, g2, g3⟩ := ((hat.ev (μ := μ) (cd := cd) (L := L) (env := env) hl (ecomp i ci sz V.length).nodes).ev
        (μ := μ) (cd := cd) (L := L) (env := env) hl1
        (ecomp v ci sz (V.length + (ecomp i ci sz V.length).nodes.length)).nodes) a x ha
      rw [← List.append_assoc]
      have := alast_ok (μ := μ) (cd := cd) (L := L) (env := env)
        ((ecomp i ci sz V.length).nodes ++ (ecomp v ci sz (V.length + (ecomp i ci sz V.length).nodes.length)).nodes)
        (.aset x (ecomp i ci sz V.length).at_ (ecomp v ci sz (V.length + (ecomp i ci sz V.length).nodes.length)).at_) hl
        (at_ := V.length + (ecomp i ci sz V.length).nodes.length + (ecomp v ci sz (V.length + (ecomp i ci sz V.length).nodes.length)).nodes.length)
        (by rw [List.length_append, Nat.add_assoc])
      refine ⟨this.1, ?_, ?_⟩
      · rw [this.2, evalFrom_append]
        simp only [Kernel.evalNode, AOp.den, toList_set, hv.2, (hi.ev _).2, g2]
      · simp only [AOp.den, size_set]; exact g3

/-! ### Tuples, and what is bound of them -/

theorem wds_len (c : Trie Nat) (r : Nat) : ∀ (vs : List Val), (wds μ cd vs c r).length = nF (kinds vs)
  | [] => rfl
  | .w _ :: vs => by simp only [wds, kinds, nF, List.length_cons, wds_len c r vs]
  | .a _ :: vs => by simp only [wds, kinds, nF, wds_len c r vs]

theorem ads_len (ac : Trie (Array Nat)) : ∀ (vs : List Val), (ads vs ac).length = nT (kinds vs)
  | [] => rfl
  | .w _ :: vs => by simp only [ads, kinds, nT, ads_len ac vs]
  | .a _ :: vs => by simp only [ads, kinds, nT, List.length_cons, ads_len ac vs]

theorem wordsOf_len : ∀ (ks : List Bool) (s : StK ks), (wordsOf ks s).length = nF ks
  | [], _ => rfl
  | [false], _ => rfl
  | [true], _ => rfl
  | false :: k' :: ks, s => congrArg (· + 1) (wordsOf_len (k' :: ks) s.2)
  | true :: k' :: ks, s => by simp only [wordsOf, nF, wordsOf_len (k' :: ks) s.2]

theorem arrsOf_len : ∀ (ks : List Bool) (s : StK ks), (arrsOf ks s).length = nT ks
  | [], _ => rfl
  | [false], _ => rfl
  | [true], _ => rfl
  | false :: k' :: ks, s => by simp only [arrsOf, nT, arrsOf_len (k' :: ks) s.2]
  | true :: k' :: ks, s => congrArg (· + 1) (arrsOf_len (k' :: ks) s.2)

/-- The tuple of what a body gives has its words and its arrays. -/
theorem packV_parts (c : Trie Nat) (ac : Trie (Array Nat)) (r : Nat) : ∀ (vs : List Val),
    wordsOf (kinds vs) (packV μ cd (kinds vs) vs c ac r) = wds μ cd vs c r ∧
      arrsOf (kinds vs) (packV μ cd (kinds vs) vs c ac r) = ads vs ac
  | [] => ⟨rfl, rfl⟩
  | [.w _] => ⟨rfl, rfl⟩
  | [.a _] => ⟨rfl, rfl⟩
  | .w e :: v :: vs => by
      have := packV_parts c ac r (v :: vs)
      cases v with
      | w _ => exact ⟨congrArg (e.den μ cd c r :: ·) this.1, this.2⟩
      | a _ => exact ⟨congrArg (e.den μ cd c r :: ·) this.1, this.2⟩
  | .a j :: v :: vs => by
      have := packV_parts c ac r (v :: vs)
      cases v with
      | w _ => exact ⟨this.1, congrArg (aval ac j :: ·) this.2⟩
      | a _ => exact ⟨this.1, congrArg (aval ac j :: ·) this.2⟩

theorem bindL_ext : ∀ (ks : List Bool) (d : Nat) (ws : List Nat) (as : List (Array Nat))
    (p : Trie Nat × Trie (Array Nat)) (lim : Nat), lim ≤ d → Ext lim p.1 (bindL ks d ws as p).1
  | [], _, _, _, _, _, _ => Ext.refl _ _
  | false :: ks, d, ws, as, p, lim, h => by
    rw [bindL_word]
    exact (Ext.put lim p.1 (nth ws 0) h).trans (bindL_ext ks (d + 1) ws.tail as _ lim (Nat.le_succ_of_le h))
      (Nat.le_refl _)
  | true :: ks, d, ws, as, _, lim, h => bindL_ext ks (d + 1) ws as.tail _ lim (Nat.le_succ_of_le h)

theorem bind_tied {V : List Nat} {A : List (List Nat)} : ∀ (ks : List Bool) (d : Nat) (iw ia wv : List Nat)
    (av : List (Array Nat)) (p : Trie Nat × Trie (Array Nat)) (q : Trie Nat × Trie Nat),
    Outs V A iw ia wv av → wv.length = nF ks → av.length = nT ks → Tied (WR V) p.1 q.1 → ATied A p.2 q.2 →
    Tied (WR V) (bindL ks d wv av p).1 (bindI ks d iw ia q).1 ∧ ATied A (bindL ks d wv av p).2 (bindI ks d iw ia q).2
  | [], _, _, _, _, _, _, _, _, _, _, ht, hat => ⟨ht, hat⟩
  | false :: ks, d, iw, ia, wv, av, p, q, ho, hw, ha, ht, hat => by
      cases wv with
      | nil => exact absurd hw (Nat.succ_ne_zero _).symm
      | cons w wv =>
        cases iw with
        | nil => have h := ho.1; cases h
        | cons i iw =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := ho
          simp only [List.map, List.cons.injEq] at h1
          exact bind_tied ks (d + 1) iw ia wv av _ _
            ⟨h1.2, h2, fun j hj => h3 j (List.mem_cons_of_mem _ hj), h4, h5⟩ (Nat.succ.inj hw) ha
            (ht.put d (v := w) (i := i) ⟨h3 i List.mem_cons_self, h1.1⟩) hat
  | true :: ks, d, iw, ia, wv, av, p, q, ho, hw, ha, ht, hat => by
      cases av with
      | nil => exact absurd ha (Nat.succ_ne_zero _).symm
      | cons a av =>
        cases ia with
        | nil => have h := ho.2.1; cases h
        | cons i ia =>
          obtain ⟨h1, h2, h3, h4, h5⟩ := ho
          simp only [List.map, List.cons.injEq] at h2
          exact bind_tied ks (d + 1) iw ia wv av _ _
            ⟨h1, h2.2, h3, fun j hj => h4 j (List.mem_cons_of_mem _ hj), fun x hx => h5 x (List.mem_cons_of_mem _ hx)⟩
            hw (Nat.succ.inj ha) ht
            (hat.put d (a := a) (i := i) (h4 i List.mem_cons_self) h2.1 (h5 a List.mem_cons_self))

theorem puts_tied {V : List Nat} : ∀ (vs is : List Nat) (d : Nat) (cv ci : Trie Nat), Tied (WR V) cv ci →
    is.map (nth V) = vs → (∀ i, i ∈ is → i < V.length) → Tied (WR V) (puts cv d vs) (puts ci d is)
  | [], [], _, _, _, ht, _, _ => ht
  | [], _ :: _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | v :: vs, i :: is, d, cv, ci, ht, h, hb => by
      simp only [List.map, List.cons.injEq] at h
      exact puts_tied vs is (d + 1) _ _ (ht.put d (v := v) (i := i) ⟨hb i List.mem_cons_self, h.1⟩) h.2
        fun j hj => hb j (List.mem_cons_of_mem _ hj)

theorem aputs_tied {A : List (List Nat)} : ∀ (vs : List (Array Nat)) (is : List Nat) (d : Nat) (ac : Trie (Array Nat))
    (ai : Trie Nat), ATied A ac ai → is.map (Kernel.anth A) = vs.map Array.toList → (∀ i, i ∈ is → i < A.length) →
    (∀ x, x ∈ vs → x.size < W) → ATied A (aputs ac d vs) (puts ai d is)
  | [], [], _, _, _, ht, _, _, _ => ht
  | [], _ :: _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp at h
  | v :: vs, i :: is, d, ac, ai, ht, h, hb, hs => by
      simp only [List.map, List.cons.injEq] at h
      exact aputs_tied vs is (d + 1) _ _ (ht.put d (a := v) (i := i) (hb i List.mem_cons_self) h.1 (hs v List.mem_cons_self))
        h.2 (fun j hj => hb j (List.mem_cons_of_mem _ hj)) fun x hx => hs x (List.mem_cons_of_mem _ hx)

/-! ### Nodes that read only what was there before them -/

theorem ev_block (V : List Nat) (A : List (List Nat)) (hl : V.length = A.length) :
    ∀ (ns : List Kernel.Node) (X : List Nat) (Y : List (List Nat)),
      (∀ nd, nd ∈ ns → Kernel.ReadsBelow V.length nd) →
      ev ns (V ++ X) (A ++ Y) =
        (V ++ (X ++ ns.map fun nd => (Kernel.evalNode μ cd L env V A nd).1),
          A ++ (Y ++ ns.map fun nd => (Kernel.evalNode μ cd L env V A nd).2))
  | [], X, Y, _ => by simp [Kernel.evalFrom]
  | nd :: ns, X, Y, h => by
      have hc : Kernel.evalNode μ cd L env (V ++ X) (A ++ Y) nd = Kernel.evalNode μ cd L env V A nd :=
        Kernel.evalNode_congr μ cd L env (fun i hi => nth_append_left V X i hi)
          (fun i hi => Kernel.anth_append_left A Y i (hl ▸ hi)) nd (h nd List.mem_cons_self)
      rw [Kernel.evalFrom, hc, List.append_assoc, List.append_assoc,
        ev_block V A hl ns _ _ fun x hx => h x (List.mem_cons_of_mem _ hx)]
      simp [List.append_assoc]

theorem allBelow_of {k : Nat} : ∀ (l : List Nat), (∀ i, i ∈ l → i < k) → allBelow k l
  | [], _ => trivial
  | x :: l, h => ⟨h x List.mem_cons_self, allBelow_of l fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

theorem allBelow_app {k : Nat} {l l' : List Nat} (h : ∀ i, i ∈ l → i < k) (h' : ∀ i, i ∈ l' → i < k) :
    allBelow k (l ++ l') :=
  allBelow_of _ fun i hi => (List.mem_append.1 hi).elim (h i) (h' i)

theorem nth_at : ∀ (pre r : List Nat), nth (pre ++ r) pre.length = nth r 0
  | pre, r => by
      have := nth_append_right pre r 0
      rwa [Nat.add_zero] at this

theorem anth_at : ∀ (pre r : List (List Nat)), Kernel.anth (pre ++ r) pre.length = Kernel.anth r 0
  | [], _ => rfl
  | _ :: pre, r => by simpa [Kernel.anth] using anth_at pre r

theorem map_nth_range : ∀ (l pre r : List Nat), (List.range' pre.length l.length).map (nth (pre ++ (l ++ r))) = l
  | [], _, _ => rfl
  | x :: l, pre, r => by
      have ih := map_nth_range l (pre ++ [x]) r
      rw [List.length_append, List.length_singleton, List.append_assoc] at ih
      simp only [List.length_cons, List.range'_succ, List.map, nth_at, List.cons_append, nth]
      exact congrArg (x :: ·) ih

theorem map_anth_range : ∀ (l pre r : List (List Nat)),
    (List.range' pre.length l.length).map (Kernel.anth (pre ++ (l ++ r))) = l
  | [], _, _ => rfl
  | x :: l, pre, r => by
      have ih := map_anth_range l (pre ++ [x]) r
      rw [List.length_append, List.length_singleton, List.append_assoc] at ih
      simp only [List.length_cons, List.range'_succ, List.map, anth_at, List.cons_append, Kernel.anth]
      exact congrArg (x :: ·) ih

/-- Nodes after `V`: first those of some words, then those of some arrays. -/
theorem outs_block (V : List Nat) (A : List (List Nat)) (Ws Zs : List Nat) (Bl : List (List Nat)) (avs : List (Array Nat))
    (hl : V.length = A.length) (hb : Bl.length = Ws.length) (hz : Zs.length = avs.length) (hs : ∀ x, x ∈ avs → x.size < W) :
    Outs (V ++ (Ws ++ Zs)) (A ++ (Bl ++ avs.map Array.toList)) (List.range' V.length Ws.length)
      (List.range' (V.length + Ws.length) avs.length) Ws avs := by
  refine ⟨map_nth_range Ws V Zs, ?_, ?_, ?_, hs⟩
  · have := map_anth_range (avs.map Array.toList) (A ++ Bl) []
    rw [List.length_append, List.length_map, List.append_nil, List.append_assoc, ← hl, hb] at this
    exact this
  · intro i hi
    have := (List.mem_range'_1.1 hi).2
    simp only [List.length_append]
    omega
  · intro i hi
    have := (List.mem_range'_1.1 hi).2
    simp only [List.length_append, List.length_map]
    omega

theorem ites_len (c : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length → (ites c xs ys).length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | _ :: xs, _ :: ys, h => by simp only [ites, List.length_cons, ites_len c xs ys (Nat.succ.inj h)]

theorem aites_len (c : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length → (aites c xs ys).length = xs.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | _ :: xs, _ :: ys, h => by simp only [aites, List.length_cons, aites_len c xs ys (Nat.succ.inj h)]

theorem ites_vals (V : List Nat) (A : List (List Nat)) (c : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    (ites c xs ys).map (fun nd => (Kernel.evalNode μ cd L env V A nd).1) =
      if nth V c = 0 then ys.map (nth V) else xs.map (nth V)
  | [], [], _ => by simp [ites]
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, h => by
      have ih := ites_vals V A c xs ys (Nat.succ.inj h)
      show (if nth V c = 0 then nth V y else nth V x) :: (ites c xs ys).map _ = _
      rw [ih]
      split <;> rfl

theorem aites_vals (V : List Nat) (A : List (List Nat)) (c : Nat) : ∀ (xs ys : List Nat), xs.length = ys.length →
    (aites c xs ys).map (fun nd => (Kernel.evalNode μ cd L env V A nd).2) =
      if nth V c = 0 then ys.map (Kernel.anth A) else xs.map (Kernel.anth A)
  | [], [], _ => by simp [aites]
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, h => by
      have ih := aites_vals V A c xs ys (Nat.succ.inj h)
      show (if nth V c = 0 then Kernel.anth A y else Kernel.anth A x) :: (aites c xs ys).map _ = _
      rw [ih]
      split <;> rfl

theorem ites_blank (V : List Nat) (A : List (List Nat)) (c : Nat) : ∀ (xs ys : List Nat),
    ((ites c xs ys).map (fun nd => (Kernel.evalNode μ cd L env V A nd).2)).length = (ites c xs ys).length
  | _, _ => by rw [List.length_map]

/-! ### The bodies of a kernel -/

theorem turned_at (μ : Nat) (cd : Call) {Bs : List Kernel.Body} {b : Nat} {B : Kernel.Body}
    (h : Kernel.bodyAt Bs b = some B) : ∀ (n : Nat), b < n → ∀ (r : Nat) (σ : Kernel.St),
      (Kernel.loopsBelow μ cd Bs n).turned b r σ = Kernel.turns μ cd (Kernel.loopsBelow μ cd Bs b) B r σ
  | 0, hb, _, _ => absurd hb (Nat.not_lt_zero _)
  | n + 1, hb, r, σ => by
      by_cases hn : b = n
      · subst hn
        simp [Kernel.loopsBelow, h]
      · have := turned_at μ cd h n (by omega) r σ
        simpa [Kernel.loopsBelow, hn] using this

theorem called_at (μ : Nat) (cd : Call) {Bs : List Kernel.Body} {b : Nat} {B : Kernel.Body}
    (h : Kernel.bodyAt Bs b = some B) : ∀ (n : Nat), b < n → ∀ (args : Kernel.St),
      (Kernel.loopsBelow μ cd Bs n).called b args = Kernel.applied μ cd (Kernel.loopsBelow μ cd Bs b) B args
  | 0, hb, _ => absurd hb (Nat.not_lt_zero _)
  | n + 1, hb, args => by
      by_cases hn : b = n
      · subst hn
        simp [Kernel.loopsBelow, h]
      · have := called_at μ cd h n (by omega) args
        simpa [Kernel.loopsBelow, hn] using this

/-- The first of two failures. -/
def thenF (x y : Option (List Nat)) : Option (List Nat) :=
  match x with
  | some d => some d
  | none => y

theorem thenF_assoc (x y z : Option (List Nat)) : thenF (thenF x y) z = thenF x (thenF y z) := by
  cases x <;> rfl

theorem thenF_right {x y : Option (List Nat)} (h : thenF x y = none) : y = none := by
  cases x with
  | none => exact h
  | some d => cases h

/-- What one requirement fails with: its bytes where its node is zero, or
    what its loop failed with. -/
def failA (L : Kernel.Loops) (V : List Nat) (A : List (List Nat)) (q : AReq) : Option (List Nat) :=
  match q.run with
  | none => if nth V q.k = 0 then some (q.data ++ q.args.flatMap fun a => wordBytes (nth V a)) else none
  | some (b, c, i, a) => (L.turned b (nth V c) (Kernel.stOf V A i a)).failure

/-- The bytes of the first requirement that fails. -/
def failsA (L : Kernel.Loops) (V : List Nat) (A : List (List Nat)) : List AReq → Option (List Nat)
  | [] => none
  | q :: reqs => thenF (failA L V A q) (failsA L V A reqs)

theorem failsA_append (L : Kernel.Loops) (V : List Nat) (A : List (List Nat)) : ∀ (xs ys : List AReq),
    failsA L V A (xs ++ ys) = thenF (failsA L V A xs) (failsA L V A ys)
  | [], _ => rfl
  | q :: xs, ys => by
      simp only [List.cons_append, failsA, failsA_append L V A xs ys, thenF_assoc]

private theorem payload_congr {xs : List α} {f g : α → List Nat}
    (h : ∀ i ∈ xs, f i = g i) : xs.flatMap f = xs.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem failsA_zero {L : Kernel.Loops} {V : List Nat} {A : List (List Nat)} {k : Nat} (data args : List Nat)
    (reqs : List AReq) (h : nth V k = 0) : failsA L V A (⟨k, data, args, none⟩ :: reqs) = some (data ++ args.flatMap fun a => wordBytes (nth V a)) := by
  show thenF (if nth V k = 0 then some (data ++ args.flatMap fun a => wordBytes (nth V a)) else none) _ = _
  rw [if_pos h]; rfl

theorem failsA_pos {L : Kernel.Loops} {V : List Nat} {A : List (List Nat)} {k : Nat} (data args : List Nat)
    (reqs : List AReq) (h : nth V k ≠ 0) : failsA L V A (⟨k, data, args, none⟩ :: reqs) = failsA L V A reqs := by
  show thenF (if nth V k = 0 then some (data ++ args.flatMap fun a => wordBytes (nth V a)) else none) _ = _
  rw [if_neg h]; rfl

theorem failsA_some {L : Kernel.Loops} {V : List Nat} {A : List (List Nat)} {reqs : List AReq} {d : List Nat}
    (h : failsA L V A reqs = some d) : reqs.isEmpty = false := by
  cases reqs with
  | nil => cases h
  | cons _ _ => rfl

/-- Requirements of nodes alone fail as their nodes say, whatever else
    is evaluated. -/
theorem failsA_same {L L' : Kernel.Loops} {V V' : List Nat} {A A' : List (List Nat)} : ∀ (reqs : List AReq),
    (∀ q, q ∈ reqs → q.run = none ∧ nth V' q.k = nth V q.k ∧ (∀ i ∈ q.args, nth V' i = nth V i)) → failsA L' V' A' reqs = failsA L V A reqs
  | [], _ => rfl
  | q :: reqs, h => by
      have ih := failsA_same (L := L) (L' := L') (A := A) (A' := A') reqs fun q hq => h q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1, h2, ha⟩ := h q List.mem_cons_self
      have he : (q.args.flatMap fun a => wordBytes (nth V' a)) = q.args.flatMap fun a => wordBytes (nth V a) :=
        payload_congr fun i hi => congrArg wordBytes (ha i hi)
      simp only [failsA, failA, h1, h2, he, ih]

theorem failsA_none {L : Kernel.Loops} {V : List Nat} {A : List (List Nat)} : ∀ (reqs : List AReq),
    (∀ q, q ∈ reqs → q.run = none ∧ nth V q.k ≠ 0) → failsA L V A reqs = none
  | [], _ => rfl
  | q :: reqs, h => by
      have ih := failsA_none (L := L) (A := A) reqs fun q hq => h q (List.mem_cons_of_mem _ hq)
      obtain ⟨h1, h2⟩ := h q List.mem_cons_self
      obtain ⟨k, data, args, run⟩ := q
      cases h1
      show thenF (if nth V k = 0 then some (data ++ args.flatMap fun a => wordBytes (nth V a)) else none) _ = _
      rw [ih, if_neg h2]; rfl

theorem firstFailure_rans (L : Kernel.Loops) (g : List Kernel.Node) (V : List Nat) (A : List (List Nat)) :
    ∀ (reqs : List AReq), ransOk g reqs = true → Kernel.firstFailure L g V A (reqs.map AReq.req) = failsA L V A reqs
  | [], _ => rfl
  | q :: reqs, h => by
      obtain ⟨k, data, args, run⟩ := q
      simp only [ransOk, Bool.and_eq_true] at h
      have ih := firstFailure_rans L g V A reqs h.2
      cases run with
      | none =>
        show (if nth V k = 0 then some (data ++ args.flatMap fun a => wordBytes (nth V a))
          else Kernel.firstFailure L g V A (reqs.map AReq.req)) = thenF (if nth V k = 0 then some (data ++ args.flatMap fun a => wordBytes (nth V a)) else none) _
        rw [ih]
        by_cases hz : nth V k = 0
        · rw [if_pos hz, if_pos hz]; rfl
        · rw [if_neg hz, if_neg hz]; rfl
      | some x =>
        obtain ⟨b, c, i, a⟩ := x
        have h1 := h.1
        cases hn : Kernel.nodeAt g k with
        | none => simp [hn] at h1
        | some nd =>
          cases nd <;> simp only [hn, Bool.and_eq_true, decide_eq_true_eq] at h1 <;> try (exact absurd h1 Bool.false_ne_true)
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h1
          show (match (Kernel.nodeAt g k).bind (Kernel.failureAt L V A) with
            | some d => some d
            | none => Kernel.firstFailure L g V A (reqs.map AReq.req)) = thenF (L.turned _ _ _).failure _
          rw [hn, ih]
          cases hf : (L.turned _ (nth V _) (Kernel.stOf V A _ _)).failure <;>
            simp [Kernel.failureAt, hf, thenF]

/-- A loop's requirement where its count and what it starts from are
    nodes evaluated before: it fails as that run did. -/
theorem failsA_ask {L : Kernel.Loops} {V V' : List Nat} {A A' : List (List Nat)} {b c : Nat} {i a : List Nat}
    {E : Kernel.Ended} (e : Bool) (k : Nat) (reqs : List AReq)
    (hT : L.turned b (nth V c) ⟨i.map (nth V), a.map (Kernel.anth A)⟩ = E) (hc : nth V' c = nth V c)
    (hi : ∀ x, x ∈ i → nth V' x = nth V x) (ha : ∀ x, x ∈ a → Kernel.anth A' x = Kernel.anth A x) :
    failsA L V' A' (cond e [] [⟨k, [], [], some (b, c, i, a)⟩] ++ reqs) =
      thenF (cond e none E.failure) (failsA L V' A' reqs) := by
  cases e with
  | true => rfl
  | false =>
    have hs : Kernel.stOf V' A' i a = ⟨i.map (nth V), a.map (Kernel.anth A)⟩ := by
      unfold Kernel.stOf; rw [List.map_congr_left hi, List.map_congr_left ha]
    show thenF (L.turned b (nth V' c) (Kernel.stOf V' A' i a)).failure _ = _
    rw [hs, hc, hT]; rfl

theorem failsA_ask_done {L : Kernel.Loops} {V V' : List Nat} {A A' : List (List Nat)} {b c : Nat} {i a : List Nat}
    {σ : Kernel.St} (e : Bool) (k : Nat) (reqs : List AReq)
    (hT : L.turned b (nth V c) ⟨i.map (nth V), a.map (Kernel.anth A)⟩ = .done σ) (hc : nth V' c = nth V c)
    (hi : ∀ x, x ∈ i → nth V' x = nth V x) (ha : ∀ x, x ∈ a → Kernel.anth A' x = Kernel.anth A x) :
    failsA L V' A' (cond e [] [⟨k, [], [], some (b, c, i, a)⟩] ++ reqs) = failsA L V' A' reqs := by
  rw [failsA_ask e k reqs hT hc hi ha]; cases e <;> rfl

theorem failsA_ask_failed {L : Kernel.Loops} {V V' : List Nat} {A A' : List (List Nat)} {b c : Nat} {i a : List Nat}
    {d : List Nat} (k : Nat) (reqs : List AReq)
    (hT : L.turned b (nth V c) ⟨i.map (nth V), a.map (Kernel.anth A)⟩ = .failed d) (hc : nth V' c = nth V c)
    (hi : ∀ x, x ∈ i → nth V' x = nth V x) (ha : ∀ x, x ∈ a → Kernel.anth A' x = Kernel.anth A x) :
    failsA L V' A' (cond false [] [⟨k, [], [], some (b, c, i, a)⟩] ++ reqs) = some d := by
  rw [failsA_ask false k reqs hT hc hi ha]; rfl

/-! ### The tests around a requirement -/

/-- Every test is as its side says. -/
def gdOn (V : List Nat) : List (Nat × Bool) → Bool
  | [] => true
  | q :: g => ((nth V q.1 != 0) == q.2) && gdOn V g

/-- Every test is a node below `n`. -/
def gdIn (n : Nat) (gd : List (Nat × Bool)) : Prop := ∀ c y, (c, y) ∈ gd → c < n

theorem gdIn.mono {n m : Nat} {gd : List (Nat × Bool)} (h : gdIn n gd) (hle : n ≤ m) : gdIn m gd :=
  fun c y hc => Nat.lt_of_lt_of_le (h c y hc) hle

theorem gdIn.cons {n : Nat} {gd : List (Nat × Bool)} {c : Nat} (y : Bool) (h : gdIn n gd) (hc : c < n) :
    gdIn n ((c, y) :: gd) := fun c' y' hm => by
  cases List.mem_cons.1 hm with
  | inl e => cases e; exact hc
  | inr e => exact h c' y' e

theorem gdIn.tail {n : Nat} {gd : List (Nat × Bool)} {q : Nat × Bool} (h : gdIn n (q :: gd)) : gdIn n gd :=
  fun c y hm => h c y (List.mem_cons_of_mem _ hm)

theorem gdOn_same {V V' : List Nat} (hp : ∀ i, i < V.length → nth V' i = nth V i) :
    ∀ (gd : List (Nat × Bool)), gdIn V.length gd → gdOn V' gd = gdOn V gd
  | [], _ => rfl
  | (c, y) :: g, h => by
      show ((nth V' c != 0) == y && gdOn V' g) = ((nth V c != 0) == y && gdOn V g)
      rw [hp c (h c y List.mem_cons_self), gdOn_same hp g h.tail]

theorem gdOn_ev (ns : List Kernel.Node) {V : List Nat} (A : List (List Nat)) {gd : List (Nat × Bool)}
    (h : gdIn V.length gd) : gdOn (ev ns V A).1 gd = gdOn V gd :=
  gdOn_same (fun i hi => Kernel.evalFrom_prefix μ cd L env ns V A i hi) gd h

theorem gdOn_off {V : List Nat} {gd : List (Nat × Bool)} (q : Nat × Bool) (h : gdOn V gd = false) :
    gdOn V (q :: gd) = false := by
  show (_ && gdOn V gd) = false
  rw [h, Bool.and_false]

theorem gdOn_miss {V : List Nat} {c : Nat} (y : Bool) (gd : List (Nat × Bool)) (h : (nth V c != 0) = !y) :
    gdOn V ((c, y) :: gd) = false := by
  show ((nth V c != 0) == y && gdOn V gd) = false
  rw [h]; cases y <;> rfl

theorem bne_pos {x : Nat} (h : x ≠ 0) : (x != 0) = true := by simp [h]

theorem bne_zero {x : Nat} (h : x = 0) : (x != 0) = false := by simp [h]

/-- The tests are nodes of `V`, and each is as its side says. -/
def GdOn (gd : List (Nat × Bool)) (V : List Nat) : Prop := gdIn V.length gd ∧ gdOn V gd = true

theorem GdOn.nil (V : List Nat) : GdOn [] V := ⟨fun _ _ h => absurd h List.not_mem_nil, rfl⟩

theorem GdOn.grow {gd : List (Nat × Bool)} {V V' : List Nat} (h : GdOn gd V) (hle : V.length ≤ V'.length)
    (hp : ∀ i, i < V.length → nth V' i = nth V i) : GdOn gd V' :=
  ⟨h.1.mono hle, (gdOn_same hp gd h.1).trans h.2⟩

theorem GdOn.ev {gd : List (Nat × Bool)} {V : List Nat} (h : GdOn gd V) (ns : List Kernel.Node) (A : List (List Nat)) :
    GdOn gd (ev ns V A).1 :=
  h.grow (by rw [evalFrom_len]; exact Nat.le_add_right _ _) fun i hi => Kernel.evalFrom_prefix μ cd L env ns V A i hi

theorem GdOn.app {gd : List (Nat × Bool)} {V : List Nat} (h : GdOn gd V) (X : List Nat) : GdOn gd (V ++ X) :=
  h.grow (by rw [List.length_append]; exact Nat.le_add_right _ _) fun i hi => nth_append_left V X i hi

theorem GdOn.cons {gd : List (Nat × Bool)} {V : List Nat} {c : Nat} (y : Bool) (h : GdOn gd V) (hc : c < V.length)
    (hy : (nth V c != 0) = y) : GdOn ((c, y) :: gd) V :=
  ⟨h.1.cons y hc, by
    show ((nth V c != 0) == y && gdOn V gd) = true
    rw [hy, h.2]; cases y <;> rfl⟩

/-- The chain of a requirement's tests: its last node is the node asked
    where every test is as its side says, and 1 where one is not. -/
theorem gchain_ok (one : Nat) : ∀ (gd : List (Nat × Bool)) (cur : Nat) (V : List Nat) (A : List (List Nat)),
    one < V.length → nth V one = 1 → cur < V.length → gdIn V.length gd →
    (gchain one gd cur V.length).2 < (ev (gchain one gd cur V.length).1 V A).1.length ∧
      nth (ev (gchain one gd cur V.length).1 V A).1 (gchain one gd cur V.length).2 =
        if gdOn V gd = true then nth V cur else 1
  | [], cur, V, A, _, _, hc, _ => ⟨hc, (if_pos (show gdOn V ([] : List (Nat × Bool)) = true from rfl)).symm⟩
  | (c, y) :: g, cur, V, A, h1, h1v, hc, hg => by
      have hv : (Kernel.evalNode μ cd L env V A (cond y (Kernel.Node.ite c cur one) (Kernel.Node.ite c one cur))).1 =
          if ((nth V c != 0) == y) = true then nth V cur else 1 := by
        cases y with
        | true =>
          show (if nth V c = 0 then nth V one else nth V cur) = _
          by_cases hz : nth V c = 0 <;> simp [hz, h1v]
        | false =>
          show (if nth V c = 0 then nth V cur else nth V one) = _
          by_cases hz : nth V c = 0 <;> simp [hz, h1v]
      have hlen : (V ++ [(Kernel.evalNode μ cd L env V A (cond y (Kernel.Node.ite c cur one) (Kernel.Node.ite c one cur))).1]).length =
          V.length + 1 := by rw [List.length_append, List.length_singleton]
      have ih := gchain_ok one g V.length
        (V ++ [(Kernel.evalNode μ cd L env V A (cond y (Kernel.Node.ite c cur one) (Kernel.Node.ite c one cur))).1])
        (A ++ [(Kernel.evalNode μ cd L env V A (cond y (Kernel.Node.ite c cur one) (Kernel.Node.ite c one cur))).2])
        (by rw [hlen]; exact Nat.lt_succ_of_lt h1) ((nth_append_left V _ one h1).trans h1v)
        (by rw [hlen]; exact Nat.lt_succ_self _) (hg.tail.mono (by rw [hlen]; exact Nat.le_succ _))
      rw [hlen, nth_snoc, gdOn_same (fun i hi => nth_append_left V _ i hi) g hg.tail] at ih
      refine ⟨ih.1, ih.2.trans ?_⟩
      show _ = if ((nth V c != 0) == y && gdOn V g) = true then nth V cur else 1
      rw [hv]
      cases ((nth V c != 0) == y) <;> cases gdOn V g <;> rfl

theorem gcomp_ok (gd : List (Nat × Bool)) (q : Nat) (V : List Nat) (A : List (List Nat)) (hq : q < V.length)
    (hg : gdIn V.length gd) :
    (gcomp gd q V.length).2 < (ev (gcomp gd q V.length).1 V A).1.length ∧
      nth (ev (gcomp gd q V.length).1 V A).1 (gcomp gd q V.length).2 = if gdOn V gd = true then nth V q else 1 := by
  cases gd with
  | nil => exact ⟨hq, (if_pos (show gdOn V ([] : List (Nat × Bool)) = true from rfl)).symm⟩
  | cons p g =>
    have hlen : (V ++ [1]).length = V.length + 1 := by rw [List.length_append, List.length_singleton]
    have ih := gchain_ok (μ := μ) (cd := cd) (L := L) (env := env) V.length (p :: g) q (V ++ [1]) (A ++ [[]])
      (by rw [hlen]; exact Nat.lt_succ_self _) (nth_snoc V 1) (by rw [hlen]; exact Nat.lt_succ_of_lt hq)
      (hg.mono (by rw [hlen]; exact Nat.le_succ _))
    rw [hlen, gdOn_same (fun i hi => nth_append_left V _ i hi) (p :: g) hg, nth_append_left V _ q hq] at ih
    exact ih

/-- What a side of an `if` asks, under its tests: nodes alone, each there,
    and none zero where a test is not as its side says (`on` false). -/
def Quiet (on : Bool) (V : List Nat) (reqs : List AReq) : Prop :=
  ∀ q, q ∈ reqs → q.run = none ∧ q.k < V.length ∧ (∀ i ∈ q.args, i < V.length) ∧ (on = false → nth V q.k ≠ 0)

theorem Quiet.nil (on : Bool) (V : List Nat) : Quiet on V [] := fun _ h => absurd h List.not_mem_nil

theorem Quiet.grow {on on' : Bool} {V V' : List Nat} {reqs : List AReq} (h : Quiet on V reqs)
    (hon : on' = false → on = false) (hle : V.length ≤ V'.length) (hp : ∀ i, i < V.length → nth V' i = nth V i) :
    Quiet on' V' reqs := fun q hq =>
  ⟨(h q hq).1, Nat.lt_of_lt_of_le (h q hq).2.1 hle,
    fun i hi => Nat.lt_of_lt_of_le ((h q hq).2.2.1 i hi) hle, fun ho => by
    rw [hp _ (h q hq).2.1]; exact (h q hq).2.2.2 (hon ho)⟩

theorem Quiet.ev {on : Bool} {V : List Nat} {reqs : List AReq} (h : Quiet on V reqs) (ns : List Kernel.Node)
    (A : List (List Nat)) : Quiet on (ev ns V A).1 reqs :=
  h.grow id (by rw [evalFrom_len]; exact Nat.le_add_right _ _) fun i hi => Kernel.evalFrom_prefix μ cd L env ns V A i hi

theorem Quiet.on_eq {on on' : Bool} {V : List Nat} {reqs : List AReq} (h : Quiet on V reqs) (e : on = on') :
    Quiet on' V reqs := e ▸ h

theorem Quiet.off {on on' : Bool} {V : List Nat} {reqs : List AReq} (h : Quiet on V reqs)
    (hon : on' = false → on = false) : Quiet on' V reqs := h.grow hon (Nat.le_refl _) fun _ _ => rfl

theorem Quiet.append {on : Bool} {V : List Nat} {xs ys : List AReq} (h1 : Quiet on V xs) (h2 : Quiet on V ys) :
    Quiet on V (xs ++ ys) := fun q hq => (List.mem_append.1 hq).elim (h1 q) (h2 q)

theorem Quiet.cons {on : Bool} {V : List Nat} {k : Nat} (data args : List Nat) {reqs : List AReq} (ha : ∀ i ∈ args, i < V.length) (hk : k < V.length)
    (hv : on = false → nth V k ≠ 0) (h : Quiet on V reqs) : Quiet on V (⟨k, data, args, none⟩ :: reqs) := fun q hq => by
  cases List.mem_cons.1 hq with
  | inl e => rw [e]; exact ⟨rfl, hk, ha, hv⟩
  | inr e => exact h q e

/-- They fail as they did, whatever is evaluated after. -/
theorem Quiet.same {on : Bool} {V V' : List Nat} {reqs : List AReq} (h : Quiet on V reqs) (L L' : Kernel.Loops)
    (A A' : List (List Nat)) (hp : ∀ i, i < V.length → nth V' i = nth V i) :
    failsA L' V' A' reqs = failsA L V A reqs :=
  failsA_same reqs fun q hq => ⟨(h q hq).1, hp _ (h q hq).2.1, fun i hi => hp i ((h q hq).2.2.1 i hi)⟩

/-- None fails where a test is not as its side says. -/
theorem Quiet.none {V V' : List Nat} {reqs : List AReq} (h : Quiet false V reqs) (L : Kernel.Loops)
    (A' : List (List Nat)) (hp : ∀ i, i < V.length → nth V' i = nth V i) : failsA L V' A' reqs = none :=
  failsA_none reqs fun q hq => ⟨(h q hq).1, by rw [hp _ (h q hq).2.1]; exact (h q hq).2.2.2 rfl⟩

theorem nth_ev_app (ns : List Kernel.Node) (V X : List Nat) (A Y : List (List Nat)) (i : Nat) (h : i < V.length) :
    nth (ev ns (V ++ X) (A ++ Y)).1 i = nth V i :=
  (Kernel.evalFrom_prefix μ cd L env ns _ _ i (by rw [List.length_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).trans
    (nth_append_left V X i h)

theorem anth_ev_app (ns : List Kernel.Node) (V X : List Nat) (A Y : List (List Nat)) (i : Nat) (h : i < A.length) :
    Kernel.anth (ev ns (V ++ X) (A ++ Y)).2 i = Kernel.anth A i :=
  (Kernel.evalFrom_aprefix μ cd L env ns _ _ i (by rw [List.length_append]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))).trans
    (Kernel.anth_append_left A Y i h)

theorem ev_block0 (V : List Nat) (A : List (List Nat)) (hl : V.length = A.length) (ns : List Kernel.Node)
    (h : ∀ nd, nd ∈ ns → Kernel.ReadsBelow V.length nd) :
    ev ns V A =
      (V ++ ns.map fun nd => (Kernel.evalNode μ cd L env V A nd).1,
        A ++ ns.map fun nd => (Kernel.evalNode μ cd L env V A nd).2) := by
  have := ev_block (μ := μ) (cd := cd) (L := L) (env := env) V A hl ns [] [] h
  simpa using this

end

theorem bodyAt_left : ∀ (xs ys : List Kernel.Body) (j : Nat) (B : Kernel.Body),
    Kernel.bodyAt xs j = some B → Kernel.bodyAt (xs ++ ys) j = some B
  | [], _, _, _, h => by simp [Kernel.bodyAt] at h
  | _ :: _, _, 0, _, h => h
  | _ :: xs, ys, j + 1, B, h => bodyAt_left xs ys j B h

theorem bodyAt_right : ∀ (xs ys : List Kernel.Body) (j : Nat), Kernel.bodyAt (xs ++ ys) (xs.length + j) = Kernel.bodyAt ys j
  | [], _, j => by simp
  | _ :: xs, ys, j => by
      rw [List.cons_append, List.length_cons, show xs.length + 1 + j = xs.length + j + 1 by omega]
      exact bodyAt_right xs ys j

/-! ### What a body asks under the tests around it -/

section
variable {μ : Nat} {cd : Call} {L : Kernel.Loops} {env : Kernel.Env} {fm : FnTable}

theorem vcomp_lens (ci ai : Trie Nat) (sz : Nat) : ∀ (vals : List Val) (n : Nat), (vcomp vals ci ai sz n).ok = true →
    (vcomp vals ci ai sz n).ws.length = nF (kinds vals) ∧ (vcomp vals ci ai sz n).as.length = nT (kinds vals)
  | [], _, _ => ⟨rfl, rfl⟩
  | .w e :: vs, n, h => by
      simp only [vcomp, Bool.and_eq_true] at h ⊢
      have ih := vcomp_lens ci ai sz vs _ h.2
      exact ⟨by simp only [List.length_cons, kinds, nF, ih.1], by simp only [kinds, nT, ih.2]⟩
  | .a j :: vs, n, h => by
      simp only [vcomp] at h ⊢
      cases hj : ai.get j with
      | none => simp only [hj] at h; exact absurd h Bool.false_ne_true
      | some i =>
        simp only [hj] at h ⊢
        have ih := vcomp_lens ci ai sz vs n h
        exact ⟨by simp only [kinds, nF, ih.1], by simp only [List.length_cons, kinds, nT, ih.2]⟩

/-- What a body gives is as many nodes as its words and its arrays. -/
theorem comp_lens : ∀ (p : Ap) (gd : List (Nat × Bool)) (top : Bool) (cnt : Option Nat) (B : Trie Nat) (tp nb : Nat)
    (ci ai : Trie Nat) (sz n : Nat), (p.comp fm gd top cnt B tp nb ci ai sz n).ok = true →
    (p.comp fm gd top cnt B tp nb ci ai sz n).ws.length = nF (kinds p.rets) ∧
      (p.comp fm gd top cnt B tp nb ci ai sz n).as.length = nT (kinds p.rets)
  | .ret vals, _, _, _, _, _, _, ci, ai, sz, n, h => vcomp_lens ci ai sz vals n h
  | .word d o rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, h => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      exact comp_lens rest _ _ _ _ _ _ _ _ _ _ h.2
  | .arr d o rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, h => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      exact comp_lens rest _ _ _ _ _ _ _ _ _ _ h.2
  | .req orElse t data args rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, h => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      exact comp_lens rest _ _ _ _ _ _ _ _ _ _ h.1.2
  | .join t a b ks at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, h => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      exact comp_lens rest _ _ _ _ _ _ _ _ _ _ h.2
  | .loop count ks init cw wc ca body at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, h => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      exact comp_lens rest _ _ _ _ _ _ _ _ _ _ h.2
  | .call g args ks at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, h => by
      simp only [Ap.comp] at h ⊢
      cases hg : fnAt fm g with
      | none => simp only [hg] at h; exact absurd h Bool.false_ne_true
      | some q =>
        obtain ⟨b, pk, rk, mask⟩ := q
        simp only [hg, Bool.and_eq_true] at h ⊢
        exact comp_lens rest _ _ _ _ _ _ _ _ _ _ h.2

/-- Under a test, what a body asks is of nodes alone, each evaluated by
    its end, and none zero where a test is not as its side says. -/
theorem ap_quiet : ∀ (p : Ap) (gd : List (Nat × Bool)) (top : Bool) (cnt : Option Nat) (B : Trie Nat) (tp nb : Nat)
    (ci ai : Trie Nat) (sz n : Nat) (V : List Nat) (A : List (List Nat)),
    (p.comp fm gd top cnt B tp nb ci ai sz n).ok = true → V.length = n → gd ≠ [] → gdIn V.length gd →
    Quiet (gdOn V gd) (Kernel.evalFrom μ cd L env (p.comp fm gd top cnt B tp nb ci ai sz n).nodes V A).1
      (p.comp fm gd top cnt B tp nb ci ai sz n).reqs
  | .ret vals, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Quiet.nil _ _
  | .word d o rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, V, A, h, hn, hne, hg => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      rw [evalFrom_append]
      refine Quiet.on_eq (ap_quiet rest gd top cnt _ _ _ _ _ sz _ _ _ h.2 ?_ hne ?_) ?_
      · rw [evalFrom_len, hn]
      · exact hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)
      · exact gdOn_ev _ _ hg
  | .arr d o rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, V, A, h, hn, hne, hg => by
      simp only [Ap.comp, Bool.and_eq_true] at h ⊢
      rw [evalFrom_append]
      refine Quiet.on_eq (ap_quiet rest gd top cnt _ _ _ _ _ sz _ _ _ h.2 ?_ hne ?_) ?_
      · rw [evalFrom_len, hn]
      · exact hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)
      · exact gdOn_ev _ _ hg
  | .req orElse t data args rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, V, A, h, hn, hne, hg => by
      simp only [Ap.comp, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨⟨_, ha⟩, hrc⟩, hf⟩, hlt⟩ := h
      rw [evalFrom_append, evalFrom_append]
      have hl1 : (Kernel.evalFrom μ cd L env (ecomp (cond orElse t.word t.nword) ci sz n).nodes V A).1.length =
          n + (ecomp (cond orElse t.word t.nword) ci sz n).nodes.length := by rw [evalFrom_len, hn]
      have hg1 : gdIn (Kernel.evalFrom μ cd L env (ecomp (cond orElse t.word t.nword) ci sz n).nodes V A).1.length gd :=
        hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)
      have gc := gcomp_ok (μ := μ) (cd := cd) (L := L) (env := env) gd (ecomp (cond orElse t.word t.nword) ci sz n).at_
        (Kernel.evalFrom μ cd L env (ecomp (cond orElse t.word t.nword) ci sz n).nodes V A).1
        (Kernel.evalFrom μ cd L env (ecomp (cond orElse t.word t.nword) ci sz n).nodes V A).2
        (by rw [hl1]; exact hlt) hg1
      rw [hl1, gdOn_ev _ _ hg] at gc
      refine Quiet.cons data _ ?_ ?_ ?_ ?_
      · intro i hi
        have hlt' := of_decide_eq_true (List.all_eq_true.mp ha i hi)
        simp only [evalFrom_len]
        omega
      · exact Nat.lt_of_lt_of_le gc.1 (by simp only [evalFrom_len]; omega)
      · intro ho
        rw [Kernel.evalFrom_prefix μ cd L env _ _ _ _ gc.1, gc.2, if_neg (by rw [ho]; exact Bool.false_ne_true)]
        exact Nat.succ_ne_zero 0
      · refine Quiet.on_eq (ap_quiet rest gd top cnt _ _ _ _ _ sz _ _ _ hf ?_ hne ?_) ?_
        · rw [evalFrom_len, hl1]
        · exact hg1.mono (by simp only [evalFrom_len]; omega)
        · rw [gdOn_ev _ _ hg1, gdOn_ev _ _ hg]
  | .join t a b ks at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, V, A, h, hn, hne, hg => by
      simp only [Ap.comp, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨hle, hrc⟩, hfa⟩, hfb⟩, hlt⟩, hka⟩, hkb⟩, hf⟩ := h
      have hla := comp_lens _ _ _ _ _ _ _ _ _ _ _ hfa
      have hlb := comp_lens _ _ _ _ _ _ _ _ _ _ _ hfb
      rw [hka] at hla
      rw [hkb] at hlb
      rw [evalFrom_append, evalFrom_append, evalFrom_append, evalFrom_append]
      refine Quiet.append ?_ (Quiet.append ?_ ?_)
      · refine Quiet.off (Quiet.ev (Quiet.ev (Quiet.ev (ap_quiet a _ false cnt B tp nb ci ai sz _ _ _ hfa ?_
          (List.cons_ne_nil _ _) ?_) _ _) _ _) _ _) ?_
        · rw [evalFrom_len, hn]
        · exact (hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)).cons _ (by rw [evalFrom_len, hn]; exact hlt)
        · intro ho
          exact gdOn_off _ ((gdOn_ev _ _ hg).trans ho)
      · refine Quiet.off (Quiet.ev (Quiet.ev (ap_quiet b _ false cnt B tp _ ci ai sz _ _ _ hfb ?_
          (List.cons_ne_nil _ _) ?_) _ _) _ _) ?_
        · rw [evalFrom_len, evalFrom_len, hn]
        · exact (hg.mono (by rw [evalFrom_len, evalFrom_len]; omega)).cons _ (by rw [evalFrom_len, evalFrom_len, hn]; omega)
        · intro ho
          refine gdOn_off _ (Eq.trans ?_ ho)
          rw [gdOn_ev, gdOn_ev _ _ hg]
          exact hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)
      · refine Quiet.on_eq (ap_quiet rest gd top cnt _ _ _ _ _ sz _ _ _ hf ?_ hne ?_) ?_
        · simp only [evalFrom_len, hn, List.length_append, ites_len _ _ _ (hla.1.trans hlb.1.symm),
            aites_len _ _ _ (hla.2.trans hlb.2.symm), hla.1, hla.2]
          omega
        · exact hg.mono (by simp only [evalFrom_len]; omega)
        · rw [gdOn_ev, gdOn_ev, gdOn_ev, gdOn_ev _ _ hg] <;> exact hg.mono (by simp only [evalFrom_len]; omega)
  | .loop count ks init cw wc ca body at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, V, A, h, hn, hne, hg => by
      simp only [Ap.comp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h ⊢
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle, hrc⟩, hri⟩, hrw⟩, hra⟩, hfb⟩, hnz, hreq⟩, hki⟩, hkb⟩, hwc⟩, hf⟩ := h
      have he := hreq.elim id fun h' => absurd h'.1.2 hne
      simp only [he, List.isEmpty_nil, cond_true, List.nil_append]
      rw [evalFrom_append, evalFrom_append, evalFrom_append, evalFrom_append, evalFrom_append]
      refine Quiet.on_eq (ap_quiet rest gd top cnt _ _ _ _ _ sz _ _ _ hf ?_ hne ?_) ?_
      · simp only [evalFrom_len, hn, List.length_append, List.length_map, List.length_range']
        omega
      · exact hg.mono (by simp only [evalFrom_len]; omega)
      · rw [gdOn_ev, gdOn_ev, gdOn_ev, gdOn_ev, gdOn_ev _ _ hg] <;> exact hg.mono (by simp only [evalFrom_len]; omega)
  | .call g args ks at_ rest, gd, top, cnt, B, tp, nb, ci, ai, sz, n, V, A, h, hn, hne, hg => by
      simp only [Ap.comp] at h ⊢
      cases hfn : fnAt fm g with
      | none => simp only [hfn] at h; exact absurd h Bool.false_ne_true
      | some q =>
        obtain ⟨b, pk, rk, mask⟩ := q
        simp only [hfn, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        rw [evalFrom_append, evalFrom_append]
        refine Quiet.on_eq (ap_quiet rest gd top cnt _ _ _ _ _ sz _ _ _ h.2 ?_ hne ?_) ?_
        · simp only [evalFrom_len, hn, List.length_append, List.length_map, List.length_range']
          omega
        · exact hg.mono (by simp only [evalFrom_len]; omega)
        · rw [gdOn_ev, gdOn_ev _ _ hg]
          exact hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)

end

/-! ### A body -/

section
variable {μ : Nat} {cd : Call}

theorem hiBelow_lt {B : Trie Nat} {tp : Nat} {ctx : Trie Nat} {r : Nat} (hb : Inv B tp ctx) (e : E)
    (h : hiBelow B e = true) : e.den μ cd ctx r < W := by
  unfold hiBelow at h
  cases hh : e.hi B with
  | none => rw [hh] at h; exact absurd h Bool.false_ne_true
  | some x =>
    simp only [hh, decide_eq_true_eq] at h
    exact Nat.lt_of_le_of_lt (hi_sound μ cd r hb e x hh) h

/-- The word invariant is about successful returns. The check follows the
    same continuation through either side and makes no assumption on a
    nested computation's result. -/
def WordsFit : List Bool → List Nat → Prop
  | _, [] => True
  | m, x :: xs => (m.headD false = true → x < W) ∧ WordsFit m.tail xs

theorem fitVals_ok {B : Trie Nat} {tp : Nat} {c : Trie Nat} (hb : Inv B tp c) (r : Nat) :
    ∀ vs m, fitVals B vs m = true → WordsFit m (wds μ cd vs c r)
  | [], _, _ => by simp [WordsFit, wds]
  | .a _ :: vs, m, h => fitVals_ok hb r vs m h
  | .w e :: vs, m, h => by
    simp only [fitVals, Bool.and_eq_true] at h
    rw [wds, WordsFit]
    exact ⟨fun hm => hiBelow_lt hb e (by have g := h.1; rw [hm] at g; exact g), fitVals_ok hb r vs m.tail h.2⟩

theorem fitMask_ok (B : Trie Nat) (vs : List Val) : fitVals B vs (fitMask B vs) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih => cases v <;> simp [fitMask, fitVals, ih, List.headD]

theorem WordsFit.both {a b : List Bool} {ws : List Nat} (h : WordsFit a ws ∨ WordsFit b ws) :
    WordsFit (List.zipWith (· && ·) a b) ws := by
  induction ws generalizing a b with
  | nil => trivial
  | cons w ws ih =>
    rw [WordsFit, WordsFit] at h
    rw [WordsFit]
    constructor
    · intro hm
      cases a <;> cases b <;> simp [List.headD] at hm
      exact h.elim (fun l => l.1 hm.1) (fun r => r.1 hm.2)
    · rw [List.tail_zipWith]
      exact ih (h.imp And.right And.right)

private theorem pre_lt (cd : Call) (p : Precompile) (status : Bool) (input : List Nat) :
    Kernel.projectCall status (precompileWord cd p input) < W := by
  cases status
  · unfold precompileWord
    cases precompileBytes cd p input with
    | none => exact W_pos
    | some out =>
      let bytes := ((out.take 32).map (· % 256) ++ List.replicate (32 - out.length) 0)
      have len : bytes.length = 32 := by simp [bytes]; omega
      have h := Kernel.beNat_lt bytes 0 0 (by
        intro x hx
        simp only [bytes, List.mem_append, List.mem_map, List.mem_replicate] at hx
        rcases hx with ⟨y, _, rfl⟩ | ⟨_, rfl⟩
        · exact Nat.mod_lt _ (by decide)
        · decide) (by decide)
      rw [len] at h
      exact h
  · cases precompileWord cd p input <;> first | exact W_pos | exact (by decide : 1 < W)

end

/-- What is known of the functions: function `g` is body `b` of `Bs`,
    below `nb`, and applied there it gives what `F g` does. -/
def KnownAt (μ : Nat) (cd : Call) (Bs : List Kernel.Body) (F : AFns) (fm : FnTable) (nb : Nat) : Prop :=
  ∀ g b pk rk mask, fnAt fm g = some (b, pk, rk, mask) → b < nb ∧ ∀ N, b < N → ∀ (ws : List Nat) (as : List (Array Nat)),
    ws.length = nF pk → as.length = nT pk → (∀ x, x ∈ as → x.size < W) →
    ∃ s : StK rk, F g rk ws as = .ok s ∧ WordsFit mask (wordsOf rk s) ∧
      (Kernel.loopsBelow μ cd Bs N).called b ⟨ws, as.map Array.toList⟩ =
        .done ⟨wordsOf rk s, (arrsOf rk s).map Array.toList⟩ ∧
      ∀ x, x ∈ arrsOf rk s → x.size < W

theorem KnownAt.mono {μ : Nat} {cd : Call} {Bs : List Kernel.Body} {F : AFns} {fm : FnTable} {nb nb' : Nat}
    (h : KnownAt μ cd Bs F fm nb) (hle : nb ≤ nb') : KnownAt μ cd Bs F fm nb' := fun g b pk rk mask hg =>
  ⟨Nat.lt_of_lt_of_le (h g b pk rk mask hg).1 hle, (h g b pk rk mask hg).2⟩

theorem CntInv.ext {cnt : Option Nat} {tp tp' : Nat} {ctx ctx' : Trie Nat} {r : Nat} (h : CntInv cnt tp ctx r)
    (hx : Ext tp ctx ctx') (hle : tp ≤ tp') : CntInv cnt tp' ctx' r := fun x hx' => by
  obtain ⟨h1, h2, h3⟩ := h x hx'
  rw [hx.val h1]
  exact ⟨Nat.lt_of_lt_of_le h1 hle, h2, h3⟩

theorem Inv.nil (d : Nat) (ctx : Trie Nat) : Inv .nil d ctx := fun _ _ h => by simp [Trie.get] at h

/-- The nodes of a body compute it: evaluated after `V` and `A`, where
    each variable's node has its value, the body does what its
    requirements say where the tests around it are as their sides say,
    and the nodes it ends in have what it gives: off the top whatever its
    requirements say, since no bound is learned of one there, and at the
    top where none fails. -/
def Sound (μ : Nat) (cd : Call) (Bs : List Kernel.Body) (F : AFns) (fm : FnTable) (p : Ap) : Prop :=
  ∀ (gd : List (Nat × Bool)) (top : Bool) (cnt : Option Nat) (B : Trie Nat) (tp nb : Nat) (ci ai : Trie Nat) (sz : Nat)
    (N : Nat) (env : Kernel.Env) (r : Nat) (V : List Nat) (A : List (List Nat)) (ctx : Trie Nat) (ac : Trie (Array Nat)),
    (p.comp fm gd top cnt B tp nb ci ai sz V.length).ok = true →
    KnownAt μ cd Bs F fm nb →
    (∀ j Bd, Kernel.bodyAt (p.comp fm gd top cnt B tp nb ci ai sz V.length).bodies j = some Bd →
      Kernel.bodyAt Bs (nb + j) = some Bd) →
    nb + (p.comp fm gd top cnt B tp nb ci ai sz V.length).bodies.length ≤ N →
    env.word sz = r → V.length = A.length → Tied (WR V) ctx ci → ATied A ac ai → Inv B tp ctx → CntInv cnt tp ctx r →
    ∃ (c' : Trie Nat) (a' : Trie (Array Nat)),
      (GdOn gd V → ∀ (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → Except (List Nat) α),
        p.run μ cd F ctx ac r α K =
          match failsA (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env
              (p.comp fm gd top cnt B tp nb ci ai sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env
              (p.comp fm gd top cnt B tp nb ci ai sz V.length).nodes V A).2
            (p.comp fm gd top cnt B tp nb ci ai sz V.length).reqs with
          | some d => .error d
          | none => K p.rets c' a') ∧
      (top = false ∨ failsA (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env
            (p.comp fm gd top cnt B tp nb ci ai sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env
            (p.comp fm gd top cnt B tp nb ci ai sz V.length).nodes V A).2
          (p.comp fm gd top cnt B tp nb ci ai sz V.length).reqs = none →
        WordsFit (p.comp fm gd top cnt B tp nb ci ai sz V.length).fit (wds μ cd p.rets c' r) ∧
        Outs (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env
            (p.comp fm gd top cnt B tp nb ci ai sz V.length).nodes V A).1
          (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env
            (p.comp fm gd top cnt B tp nb ci ai sz V.length).nodes V A).2
          (p.comp fm gd top cnt B tp nb ci ai sz V.length).ws (p.comp fm gd top cnt B tp nb ci ai sz V.length).as
          (wds μ cd p.rets c' r) (ads p.rets a'))

section
variable {μ : Nat} {cd : Call} {Bs : List Kernel.Body} {F : AFns} {fm : FnTable}

theorem sound_ret (vals : List Val) : Sound μ cd Bs F fm (.ret vals) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  refine ⟨ctx, ac, fun _ α K => rfl, fun _ => ?_⟩
  exact ⟨fitVals_ok hb r vals _ (fitMask_ok _ _), vcomp_ok hsz vals V A ctx ci ac ai hl ht hat hok⟩

theorem sound_word (d : Nat) (o : WOp) (rest : Ap) (ih : Sound μ cd Bs F fm rest) :
    Sound μ cd Bs F fm (.word d o rest) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  simp only [Ap.comp, Bool.and_eq_true, decide_eq_true_eq] at hok hB hN ⊢
  have ho := wcomp_ok (μ := μ) (cd := cd) (L := Kernel.loopsBelow μ cd Bs N) hsz o cnt tp V A ctx ci ac ai hl ht hat hc hb hok.1.2
  have hv : ∀ h, o.hi B = some h → o.den μ cd ctx ac r ≤ h := by
    intro h hh
    cases o with
    | of e => exact hi_sound μ cd r hb e h hh
    | aget _ _ => simp [WOp.hi] at hh
    | alen a =>
      simp only [WOp.hi, Option.some.injEq] at hh
      subst h
      have ok := hok.1.2
      simp only [wcomp] at ok
      split at ok
      · rename_i i he
        exact Nat.le_sub_one_of_lt (hat a i he).2.2
      · cases ok
    | least a b =>
      rw [WOp.den]
      simp only [WOp.hi, hiMin] at hh
      cases ha : a.hi B <;> cases hb' : b.hi B <;>
        simp only [ha, hb', reduceCtorEq, Option.some.injEq] at hh
      · subst h; exact Nat.le_trans (Nat.min_le_right _ _) (hi_sound μ cd r hb b _ hb')
      · subst h; exact Nat.le_trans (Nat.min_le_left _ _) (hi_sound μ cd r hb a _ ha)
      · subst h; exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (hi_sound μ cd r hb a _ ha),
          Nat.le_trans (Nat.min_le_right _ _) (hi_sound μ cd r hb b _ hb')⟩
    | pre p status data args =>
      simp only [WOp.hi, Option.some.injEq] at hh
      subst h
      exact le_pred_W (pre_lt cd p status _)
    | dhash o n x =>
      simp only [WOp.hi, Option.some.injEq] at hh
      subst h
      cases x <;> exact mod_W_le _
    | ahash _ _ _ _ =>
      simp only [WOp.hi, Option.some.injEq] at hh
      subst h
      exact mod_W_le _
    | nat o a b =>
      simp only [WOp.hi, Option.some.injEq] at hh
      subst h
      have ok := hok.1.2
      simp only [wcomp, Bool.and_eq_true] at ok
      exact (natE_den μ cd r hb (fs := []) (by simp [FactsOk]) o false a b ok.1).2
    | idx x =>
      simp only [WOp.hi, Option.some.injEq] at hh
      subst h
      have ok := hok.1.2
      simp only [wcomp] at ok
      split at ok
      · exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_sub_one_of_lt (hc x (of_decide_eq_true ok)).2.2)
      · cases ok
  have ih := ih gd top cnt (bput B d (o.hi B)) (d + 1) nb (ci.put (d + 1) d (wcomp B cnt ci ai sz V.length o).at_) ai sz N env r
    (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (wcomp B cnt ci ai sz V.length o).nodes V A).1
    (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (wcomp B cnt ci ai sz V.length o).nodes V A).2
    (ctx.put (d + 1) d (o.den μ cd ctx ac r)) ac
  rw [evalFrom_len] at ih
  obtain ⟨c', a', h1, h2⟩ := ih hok.2 hK hB hN hsz
    ((evalFrom_len _ _ _).symm.trans (Kernel.evalFrom_length μ cd _ env _ V A hl))
    ((ht.ev _).put d ho) (hat.ev hl _)
    (bput_inv (hb.ext (Ext.refl _ _) hok.1.1) (o.hi B) _ hv)
    (hc.ext (Ext.put tp ctx _ hok.1.1) (Nat.le_succ_of_le hok.1.1))
  refine ⟨c', a', fun hG α K => ?_, ?_⟩
  · rw [evalFrom_append]; exact h1 (hG.ev _ _) α K
  · rw [evalFrom_append]; exact h2

theorem sound_arr (d : Nat) (o : AOp) (rest : Ap) (ih : Sound μ cd Bs F fm rest) :
    Sound μ cd Bs F fm (.arr d o rest) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  simp only [Ap.comp, Bool.and_eq_true] at hok hB hN ⊢
  obtain ⟨g1, g2, g3⟩ := acomp_ok (μ := μ) (cd := cd) (L := Kernel.loopsBelow μ cd Bs N) hsz o top B tp V A ctx ci ac ai
    hl ht hat hb hok.1
  have ih := ih gd top cnt B tp nb ci (ai.put (d + 1) d (acomp top B ci ai sz V.length o).at_) sz N env r
    (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (acomp top B ci ai sz V.length o).nodes V A).1
    (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (acomp top B ci ai sz V.length o).nodes V A).2
    ctx (ac.put (d + 1) d (o.den μ cd ctx ac r))
  rw [evalFrom_len] at ih
  obtain ⟨c', a', h1, h2⟩ := ih hok.2 hK hB hN hsz
    ((evalFrom_len _ _ _).symm.trans (Kernel.evalFrom_length μ cd _ env _ V A hl))
    (ht.ev _) ((hat.ev hl _).put d g1 g2 g3) hb hc
  refine ⟨c', a', fun hG α K => ?_, ?_⟩
  · rw [evalFrom_append]; exact h1 (hG.ev _ _) α K
  · rw [evalFrom_append]; exact h2

theorem errArgs_ok {V : List Nat} {ctx ci : Trie Nat} (ht : Tied (WR V) ctx ci)
    (args : List E) (ha : (args.map (errIndex ci V.length)).all (· < V.length) = true)
    (r : Nat) {V' : List Nat} (hp : ∀ i, i < V.length → nth V' i = nth V i) :
    ((args.map (errIndex ci V.length)).flatMap fun a => wordBytes (nth V' a)) =
      args.flatMap fun x => wordBytes (x.den μ cd ctx r) := by
  rw [List.flatMap_map]
  apply payload_congr
  intro x hx
  have hlt := of_decide_eq_true (List.all_eq_true.mp ha _ (List.mem_map_of_mem hx))
  simp only [hp _ hlt]
  cases x <;> simp only [errIndex, Nat.lt_irrefl] at hlt <;> try contradiction
  rename_i k
  have h := ht k
  cases hi : ci.get k with
  | none => simp [hi] at hlt
  | some i =>
    cases hv : ctx.get k <;> rw [hi,hv] at h
    · cases h
    · simp [errIndex, hi, E.den, hv, (show Has V i _ from h).2]

theorem sound_req (orElse : Bool) (t : Cnd) (data : List Nat) (args : List E) (rest : Ap) (ih : Sound μ cd Bs F fm rest) :
    Sound μ cd Bs F fm (.req orElse t data args rest) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  simp only [Ap.comp, Bool.and_eq_true, decide_eq_true_eq] at hok hB hN ⊢
  obtain ⟨⟨⟨⟨htop, ha⟩, hrc⟩, hf⟩, hlt⟩ := hok
  have he := ecomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) hsz (cond orElse t.word t.nword) V A ctx ci
    hl ht hrc
  have hwd := word_den μ cd ctx r t
  have hl1 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A hl
  cases top with
  | true =>
    -- at the top no test is around: the node asked is the requirement's
    have hgd : gd = [] := by simpa using htop
    subst hgd
    simp only [gcomp, List.nil_append, List.length_nil, Nat.add_zero, cond_true] at hf hB hN ⊢
    rw [evalFrom_append]
    have hat_ := (he.ev (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2) (rest.comp fm [] true cnt (learnB (cond orElse (.not t) t) B tp) tp nb ci ai sz
      (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).nodes).2
    by_cases hp : (cond orElse t.word t.nword).den μ cd ctx r = 0
    · rw [failsA_zero data _ _ (hat_.trans hp), errArgs_ok (μ := μ) (cd := cd) ht args ha r (by
        intro i hi
        rw [Kernel.evalFrom_prefix μ cd _ env _ _ _ _ (by simp only [evalFrom_len]; omega)]
        rw [Kernel.evalFrom_prefix μ cd _ env _ _ _ _ (by exact hi)]
        )]
      refine ⟨ctx, ac, fun _ α K => ?_, fun h => h.elim (fun h => by cases h) (fun h => by cases h)⟩
      cases orElse with
      | false =>
        have hh : t.holds μ cd ctx r := hwd.2.1 hp
        simp only [Ap.run, if_pos hh]
      | true =>
        have hh : ¬ t.holds μ cd ctx r := hwd.1.1 hp
        simp only [Ap.run, if_neg hh]
    · rw [failsA_pos data _ _ (fun h => hp (hat_.symm.trans h))]
      have hn : ¬ (cond orElse (Cnd.not t) t).holds μ cd ctx r := by
        cases orElse with
        | false => exact fun hh => hp (hwd.2.2 hh)
        | true => exact fun hh => hp (hwd.1.2 hh)
      have ih := ih [] true cnt (learnB (cond orElse (.not t) t) B tp) tp nb ci ai sz N env r
        (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1
        (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2
        ctx ac
      rw [evalFrom_len] at ih
      obtain ⟨c', a', h1, h2⟩ := ih hf hK hB hN hsz
        ((evalFrom_len _ _ _).symm.trans hl1)
        (ht.ev _) (hat.ev hl _) (learnB_inv μ cd r hb _ hn) hc
      refine ⟨c', a', fun _ α K => ?_, h2⟩
      have h1 := h1 (GdOn.nil _) α K
      cases orElse with
      | false =>
        have hh : ¬ t.holds μ cd ctx r := fun hh => hp (hwd.2.2 hh)
        simp only [Ap.run, if_neg hh]
        exact h1
      | true =>
        have hh : t.holds μ cd ctx r :=
          @Decidable.byContradiction _ (t.dec μ cd ctx r) fun hnn => hp (hwd.1.2 hnn)
        simp only [Ap.run, if_pos hh]
        exact h1
  | false =>
    -- on a side no bound is learned: what follows is as it was, and the
    -- node asked is the last of the chain of the tests around
    simp only [cond_false] at hf hB hN ⊢
    rw [evalFrom_append, evalFrom_append]
    have hn2 : (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (gcomp gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2).1.length = V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length + (gcomp gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).1.length := by
      rw [evalFrom_len, evalFrom_len]
    have ih := ih gd false cnt B tp nb ci ai sz N env r
      (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (gcomp gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2).1
      (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (gcomp gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2).2
      ctx ac
    rw [hn2] at ih
    obtain ⟨c', a', h1, h2⟩ := ih hf hK hB hN hsz
      (hn2.symm.trans (Kernel.evalFrom_length μ cd _ env _ _ _ hl1))
      ((ht.ev _).ev _) ((hat.ev hl _).ev hl1 _) hb hc
    refine ⟨c', a', fun hG α K => ?_, fun _ => h2 (Or.inl rfl)⟩
    have hg1 : GdOn gd (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1 := hG.ev _ _
    have gc := gcomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2 he.1 hg1.1
    rw [evalFrom_len, if_pos hg1.2, he.2] at gc
    have hat_ := (Kernel.evalFrom_prefix μ cd (Kernel.loopsBelow μ cd Bs N) env (rest.comp fm gd false cnt B tp nb ci ai sz
      (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length + (gcomp gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).1.length)).nodes _ (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (gcomp gd (ecomp (cond orElse t.word t.nword) ci sz V.length).at_ (V.length + (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes.length)).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp (cond orElse t.word t.nword) ci sz V.length).nodes V A).2).2 _ gc.1).trans gc.2
    by_cases hp : (cond orElse t.word t.nword).den μ cd ctx r = 0
    · rw [failsA_zero data _ _ (hat_.trans hp), errArgs_ok (μ := μ) (cd := cd) ht args ha r (by
        intro i hi
        rw [Kernel.evalFrom_prefix μ cd _ env _ _ _ _ (by simp only [evalFrom_len]; omega)]
        rw [Kernel.evalFrom_prefix μ cd _ env _ _ _ _ (by simp only [evalFrom_len]; omega)]
        rw [Kernel.evalFrom_prefix μ cd _ env _ _ _ _ (by exact hi)]
        )]
      cases orElse with
      | false =>
        have hh : t.holds μ cd ctx r := hwd.2.1 hp
        simp only [Ap.run, if_pos hh]
      | true =>
        have hh : ¬ t.holds μ cd ctx r := hwd.1.1 hp
        simp only [Ap.run, if_neg hh]
    · rw [failsA_pos data _ _ (fun h => hp (hat_.symm.trans h))]
      have h1 := h1 ((hG.ev _ _).ev _ _) α K
      cases orElse with
      | false =>
        have hh : ¬ t.holds μ cd ctx r := fun hh => hp (hwd.2.2 hh)
        simp only [Ap.run, if_neg hh]
        exact h1
      | true =>
        have hh : t.holds μ cd ctx r :=
          @Decidable.byContradiction _ (t.dec μ cd ctx r) fun hnn => hp (hwd.1.2 hnn)
        simp only [Ap.run, if_pos hh]
        exact h1

theorem packV_parts' {ks : List Bool} {vs : List Val} (h : kinds vs = ks) (c : Trie Nat) (ac : Trie (Array Nat)) (r : Nat) :
    wordsOf ks (packV μ cd ks vs c ac r) = wds μ cd vs c r ∧ arrsOf ks (packV μ cd ks vs c ac r) = ads vs ac := by
  subst h; exact packV_parts c ac r vs

theorem ites_reads {k c : Nat} (hc : c < k) : ∀ (xs ys : List Nat), (∀ i, i ∈ xs → i < k) → (∀ i, i ∈ ys → i < k) →
    ∀ nd, nd ∈ ites c xs ys → Kernel.ReadsBelow k nd
  | [], _, _, _, nd, h => by simp [ites] at h
  | _ :: _, [], _, _, nd, h => by simp [ites] at h
  | x :: xs, y :: ys, hx, hy, nd, h => by
      simp only [ites, List.mem_cons] at h
      cases h with
      | inl h => rw [h]; exact ⟨hc, hx x List.mem_cons_self, hy y List.mem_cons_self⟩
      | inr h =>
        exact ites_reads hc xs ys (fun i hi => hx i (List.mem_cons_of_mem _ hi))
          (fun i hi => hy i (List.mem_cons_of_mem _ hi)) nd h

theorem aites_reads {k c : Nat} (hc : c < k) : ∀ (xs ys : List Nat), (∀ i, i ∈ xs → i < k) → (∀ i, i ∈ ys → i < k) →
    ∀ nd, nd ∈ aites c xs ys → Kernel.ReadsBelow k nd
  | [], _, _, _, nd, h => by simp [aites] at h
  | _ :: _, [], _, _, nd, h => by simp [aites] at h
  | x :: xs, y :: ys, hx, hy, nd, h => by
      simp only [aites, List.mem_cons] at h
      cases h with
      | inl h => rw [h]; exact ⟨hc, hx x List.mem_cons_self, hy y List.mem_cons_self⟩
      | inr h =>
        exact aites_reads hc xs ys (fun i hi => hx i (List.mem_cons_of_mem _ hi))
          (fun i hi => hy i (List.mem_cons_of_mem _ hi)) nd h

theorem fitLoop_ok {ks : List Bool} {body : Ap} {B : Trie Nat} {vs : List Val}
    (h : fitLoop ks vs body B ≠ []) :
    preservesFit ks body (fitLoop ks vs body B) = true ∧ fitVals B vs (fitLoop ks vs body B) = true := by
  simp only [fitLoop] at *
  split at * <;> try contradiction
  rename_i h1
  simp only [if_pos h1]
  refine ⟨(Bool.and_eq_true_iff.mp h1).2, ?_⟩
  exact fitMask_ok _ _

theorem fitBind_ok : ∀ (ks : List Bool) (d : Nat) (ws : List Nat) (as : List (Array Nat))
    (p : Trie Nat × Trie (Array Nat)) (B : Trie Nat) (m : List Bool), Inv B d p.1 → WordsFit m ws →
    Inv (fitBind ks d B m) (d + ks.length) (bindL ks d ws as p).1
  | [], _, _, _, _, _, _, h, _ => h
  | true :: ks, d, ws, as, p, B, m, h, hw => by
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm d ks.length 1]
    exact fitBind_ok ks (d + 1) ws as.tail (p.1, p.2.put (d + 1) d (ahd as)) B m
      (h.ext (Ext.refl _ _) (Nat.le_succ _)) hw
  | false :: ks, d, ws, as, p, B, m, h, hw => by
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm d ks.length 1, bindL_word, fitBind]
    refine fitBind_ok ks (d + 1) ws.tail as (p.1.put (d + 1) d (nth ws 0), p.2) _ _
      (bput_inv h _ _ ?_) ?_
    · intro x hx
      split at hx <;> cases hx
      rename_i hm
      apply le_pred_W
      cases ws with
      | nil => exact W_pos
      | cons w ws => rw [WordsFit] at hw; exact hw.1 hm
    · cases ws with
      | nil => trivial
      | cons w ws => rw [WordsFit] at hw; exact hw.2

theorem fits_ok (p : Ap) {m : List Bool} {α : Type} {z : α} {r : Nat} {ks : List Bool} {B : Trie Nat}
    {tp : Nat} {c : Trie Nat} {ac : Trie (Array Nat)}
    {K : List Val → Trie Nat → Trie (Array Nat) → Except (List Nat) α}
    (hb : Inv B tp c) (h : p.fits ks B tp m = true) (hr : p.run μ cd F c ac r α K = .ok z) :
    ∃ vs c' ac', K vs c' ac' = .ok z ∧ kinds vs = ks ∧ WordsFit m (wds μ cd vs c' r) := by
  induction p generalizing m ks B tp c ac K with
  | ret vs =>
    simp only [Ap.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨vs, c, ac, hr, h.1, fitVals_ok hb r vs m h.2⟩
  | word d o rest ih =>
    simp only [Ap.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Ap.run] at hr
    refine ih (bput_inv (hb.ext (Ext.refl _ _) h.1) _ _ ?_) h.2 hr
    cases o with
    | of e => exact hi_sound μ cd r hb e
    | _ => intro _ he; cases he
  | arr d o rest ih => rw [Ap.run] at hr; exact ih hb h hr
  | req b t data args rest ih =>
    cases b <;> rw [Ap.run] at hr <;> split at hr <;> first | cases hr | exact ih hb h hr
  | join t a b js d rest ia ib ir =>
    simp only [Ap.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Ap.run] at hr
    split at hr
    · obtain ⟨vs, x, y, he, hk, hw⟩ := ia hb h.1.1.2 hr
      exact ir (fitBind_ok js d _ _ (c, ac) B _ (hb.ext (Ext.refl _ _) h.1.1.1)
        (by rw [(packV_parts' hk x y r).1]; exact hw)) h.2 he
    · obtain ⟨vs, x, y, he, hk, hw⟩ := ib hb h.1.2 hr
      exact ir (fitBind_ok js d _ _ (c, ac) B _ (hb.ext (Ext.refl _ _) h.1.1.1)
        (by rw [(packV_parts' hk x y r).1]; exact hw)) h.2 he
  | loop _ js _ _ _ _ _ d _ _ ih | call _ _ js d _ ih =>
    simp only [Ap.fits, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Ap.run] at hr
    unfold Except.bind at hr
    split at hr
    · cases hr
    · rename_i s _
      exact ih (hb.ext (bindL_ext js d (wordsOf js s) (arrsOf js s) (c, ac) tp h.1)
        (Nat.le_trans h.1 (Nat.le_add_right _ _))) h.2 hr

theorem withFit_ok {B : Trie Nat} {tp d : Nat} {c : Trie Nat} {ac : Trie (Array Nat)}
    {on ks : List Bool} {ws : List Nat} {as : List (Array Nat)}
    (hb : Inv B tp c) (hd : tp ≤ d) (hw : on ≠ [] → WordsFit on ws) :
    Inv (withFit on ks d B) (d + ks.length) (bindL ks d ws as (c, ac)).1 := by
  unfold withFit
  split
  · exact hb.ext (bindL_ext ks d ws as (c, ac) tp hd) (Nat.le_trans hd (Nat.le_add_right _ _))
  · exact fitBind_ok ks d ws as (c, ac) B on (hb.ext (Ext.refl _ _) hd) (hw ‹_›)

theorem fitTurn {ks : List Bool} {body : Ap} {c : Trie Nat} {ac : Trie (Array Nat)}
    {r flag : Nat} {s s' : StK ks} {m : List Bool} (hw : WordsFit m (wordsOf ks s))
    (hf : preservesFit ks body m = true)
    (hr : body.run μ cd F (bindS ks 0 s (c, ac)).1 (bindS ks 0 s (c, ac)).2 r _
      (fun vs x y => endA μ cd ks vs x y r) = .ok (stepOf flag s')) :
    WordsFit m (wordsOf ks s') := by
  have hi := fitBind_ok ks 0 _ (arrsOf ks s) (c, ac) .nil m (Inv.nil _ _) hw
  rw [Nat.zero_add] at hi
  obtain ⟨vs, x, y, he, hk, hg⟩ := fits_ok body hi hf hr
  have eq : packV μ cd ks vs.tail x y r = s' := by
    simp only [endA, Except.ok.injEq] at he
    cases flag <;> cases ht : (hdV vs).wd μ cd x r <;> simp [ht, stepOf] at he <;> exact he
  rw [← eq]
  cases vs with
  | nil => cases hk
  | cons v vs =>
    cases v with
    | a => cases hk
    | w e =>
      simp only [kinds, List.cons.injEq] at hk
      rw [List.tail_cons, (packV_parts' hk.2 x y r).1]
      rw [wds, WordsFit] at hg; exact hg.2



/-- What follows a choice, a `for` or a call: the nodes of what it leaves
    are a block after `V`, its words and then its arrays. Any extra nodes
    (the witness of a check-only loop) extend both tables without changing
    any binding. -/
theorem sound_tail (rest : Ap) (ih : Sound μ cd Bs F fm rest) (ks : List Bool) (at_ : Nat) (extra : List Kernel.Node)
    {gd : List (Nat × Bool)} {top : Bool} {cnt : Option Nat} {B : Trie Nat} {tp nb : Nat} {ci ai : Trie Nat} {sz N : Nat} {env : Kernel.Env}
    {r : Nat} {V : List Nat} {A : List (List Nat)} {ctx : Trie Nat} {ac : Trie (Array Nat)} (n : Nat)
    (Ws Zs : List Nat) (Bl : List (List Nat)) (avs : List (Array Nat))
    (hn : V.length = n) (hl : V.length = A.length) (hw : Ws.length = nF ks) (ha : avs.length = nT ks)
    (hbl : Bl.length = Ws.length) (hz : Zs.length = avs.length) (hs : ∀ x, x ∈ avs → x.size < W)
    (ht : Tied (WR V) ctx ci) (hat : ATied A ac ai) (hb : Inv B tp ctx) (hc : CntInv cnt tp ctx r) (hle : tp ≤ at_)
    (hsz : env.word sz = r) (on : List Bool) (hfit : on ≠ [] → WordsFit on Ws) :
    let p := bindI ks at_ (List.range' n (nF ks)) (List.range' (n + nF ks) (nT ks)) (ci, ai)
    let f := rest.comp fm gd top cnt (withFit on ks at_ B) (at_ + ks.length) nb p.1 p.2 sz (n + nF ks + nT ks + extra.length)
    let L := Kernel.loopsBelow μ cd Bs N
    let out := Kernel.evalFrom μ cd L env (extra ++ f.nodes) (V ++ (Ws ++ Zs)) (A ++ (Bl ++ avs.map Array.toList))
    f.ok = true → KnownAt μ cd Bs F fm nb →
    (∀ j Bd, Kernel.bodyAt f.bodies j = some Bd → Kernel.bodyAt Bs (nb + j) = some Bd) →
    nb + f.bodies.length ≤ N →
    ∃ (c' : Trie Nat) (a' : Trie (Array Nat)),
      (GdOn gd (V ++ (Ws ++ Zs)) → ∀ (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → Except (List Nat) α),
        rest.run μ cd F (bindL ks at_ Ws avs (ctx, ac)).1 (bindL ks at_ Ws avs (ctx, ac)).2 r α K =
          match failsA L out.1 out.2 f.reqs with
          | some d => .error d
          | none => K rest.rets c' a') ∧
      (top = false ∨ failsA L out.1 out.2 f.reqs = none →
        WordsFit f.fit (wds μ cd rest.rets c' r) ∧ Outs out.1 out.2 f.ws f.as (wds μ cd rest.rets c' r) (ads rest.rets a')) := by
  dsimp only
  intro hok hK hB hN
  subst hn
  have hlen : (V ++ (Ws ++ Zs)).length = V.length + nF ks + nT ks := by
    simp only [List.length_append, hw, hz, ha]; omega
  have hl' : (V ++ (Ws ++ Zs)).length = (A ++ (Bl ++ avs.map Array.toList)).length := by
    simp only [List.length_append, List.length_map, hbl, hz, hl]
  have ho := outs_block V A Ws Zs Bl avs hl hbl hz hs
  rw [hw, ha] at ho
  have htg : Tied (WR (V ++ (Ws ++ Zs))) ctx ci := tied_grow ht fun i v hh =>
    ⟨by rw [List.length_append]; exact Nat.lt_of_lt_of_le hh.1 (Nat.le_add_right _ _),
      (nth_append_left V _ i hh.1).trans hh.2⟩
  have hatg : ATied (A ++ (Bl ++ avs.map Array.toList)) ac ai := fun k i hk => by
    obtain ⟨h1, h2, h3⟩ := hat k i hk
    exact ⟨by rw [List.length_append]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _),
      (Kernel.anth_append_left A _ i h1).trans h2, h3⟩
  obtain ⟨g1, g2⟩ := bind_tied ks at_ _ _ Ws avs (ctx, ac) (ci, ai) ho hw ha htg hatg
  have hx := bindL_ext ks at_ Ws avs (ctx, ac) tp hle
  let run := Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env extra (V ++ (Ws ++ Zs)) (A ++ (Bl ++ avs.map Array.toList))
  have he := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env extra _ _ hl'
  have ih := ih gd top cnt (withFit on ks at_ B) (at_ + ks.length) nb
    (bindI ks at_ (List.range' V.length (nF ks)) (List.range' (V.length + nF ks) (nT ks)) (ci, ai)).1
    (bindI ks at_ (List.range' V.length (nF ks)) (List.range' (V.length + nF ks) (nT ks)) (ci, ai)).2
    sz N env r run.1 run.2
    (bindL ks at_ Ws avs (ctx, ac)).1 (bindL ks at_ Ws avs (ctx, ac)).2
  unfold run at ih
  rw [evalFrom_len, hlen] at ih
  simp only [evalFrom_append]
  rw [evalFrom_len, hlen] at he
  obtain ⟨c', a', g, h⟩ := ih hok hK hB hN hsz he (g1.ev extra) (g2.ev hl' extra) (withFit_ok hb hle hfit)
    (hc.ext hx (Nat.le_trans hle (Nat.le_add_right _ _)))
  exact ⟨c', a', fun hG => g (hG.ev extra _), h⟩

theorem sound_join (t : Cnd) (a b : Ap) (ks : List Bool) (at_ : Nat) (rest : Ap)
    (iha : Sound μ cd Bs F fm a) (ihb : Sound μ cd Bs F fm b) (ih : Sound μ cd Bs F fm rest) :
    Sound μ cd Bs F fm (.join t a b ks at_ rest) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  simp only [Ap.comp, Bool.and_eq_true, decide_eq_true_eq, List.length_append] at hok hB hN ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨hle, hrc⟩, hfa⟩, hfb⟩, _⟩, hka⟩, hkb⟩, hf⟩ := hok
  have he := ecomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) hsz t.word V A ctx ci hl ht hrc
  have hl1 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A hl
  have ht1 : Tied (WR (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1) ctx ci := ht.ev _
  have hat1 : ATied (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2 ac ai := hat.ev hl _
  -- the first side
  have iha := iha (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz N env r (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2 ctx ac
  rw [evalFrom_len] at iha
  obtain ⟨ca, aa, ha1, ha2⟩ := iha hfa hK (fun j Bd h => hB j Bd (bodyAt_left _ _ j Bd h)) (by omega) hsz
    ((evalFrom_len _ _ _).symm.trans hl1) ht1 hat1 hb hc
  obtain ⟨fitA, ha2⟩ := ha2 (Or.inl rfl)
  have hl2 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2 hl1
  have ht2 : Tied (WR (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1) ctx ci := ht1.ev _
  have hat2 : ATied (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2 ac ai := hat1.ev hl1 _
  -- the second
  have ihb := ihb (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz N env r (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2 ctx ac
  simp only [evalFrom_len] at ihb
  obtain ⟨cb, ab, hb1, hb2⟩ := ihb hfb (hK.mono (Nat.le_add_right _ _))
    (fun j Bd h => by
      have := hB ((a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length + j) Bd (by rw [bodyAt_right]; exact bodyAt_left _ _ j Bd h)
      rwa [← Nat.add_assoc] at this)
    (by omega) hsz (by have h := hl2; simp only [evalFrom_len] at h; exact h) ht2 hat2 hb hc
  obtain ⟨fitB, hb2⟩ := hb2 (Or.inl trivial)
  have hl3 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2 hl2
  have ht3 : Tied (WR (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1) ctx ci := ht2.ev _
  have hat3 : ATied (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 ac ai := hat2.ev hl2 _
  have ha3 := Outs.ev (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) ha2 hl2 (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes
  have hc3 := (he.ev (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2) (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes).ev
    (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2) (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes
  have hwa : (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).ws.length = nF ks := by
    have := congrArg List.length ha3.1
    rw [List.length_map, wds_len, hka] at this; exact this
  have hwb : (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).ws.length = nF ks := by
    have := congrArg List.length hb2.1
    rw [List.length_map, wds_len, hkb] at this; exact this
  have haa : (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).as.length = nT ks := by
    have := congrArg List.length ha3.2.1
    rw [List.length_map, List.length_map, ads_len, hka] at this; exact this
  have hab : (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).as.length = nT ks := by
    have := congrArg List.length hb2.2.1
    rw [List.length_map, List.length_map, ads_len, hkb] at this; exact this
  have hblk := ev_block0 (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 hl3
    (ites (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).ws (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).ws ++ aites (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).as (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).as)
    (fun nd hnd => (List.mem_append.1 hnd).elim
      (ites_reads hc3.1 _ _ ha3.2.2.1 hb2.2.2.1 nd)
      (aites_reads hc3.1 _ _ (fun i hi => by rw [hl3]; exact ha3.2.2.2.1 i hi)
        (fun i hi => by rw [hl3]; exact hb2.2.2.2.1 i hi) nd))
  rw [List.map_append, List.map_append] at hblk
  have hiv := ites_vals (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).ws (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).ws
    (hwa.trans hwb.symm)
  have hav := aites_vals (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).as (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).as
    (haa.trans hab.symm)
  rw [ha3.1, hb2.1] at hiv
  rw [ha3.2.1, hb2.2.1] at hav
  have hwd := (word_den μ cd ctx r t).1
  have hcA : Has (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (ecomp t.word ci sz V.length).at_ (t.word.den μ cd ctx r) := he.ev _
  -- what the side taken asks is of nodes evaluated by its end, and the
  -- other side asks nothing that fails
  have hqa : gdIn V.length gd → Quiet (gdOn (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (((ecomp t.word ci sz V.length).at_, true) :: gd)) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).reqs := fun hg =>
    ap_quiet a (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2 hfa
      (evalFrom_len _ _ _) (List.cons_ne_nil _ _)
      ((hg.mono (by rw [evalFrom_len]; exact Nat.le_add_right _ _)).cons true he.1)
  have hqb : gdIn V.length gd → Quiet (gdOn (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (((ecomp t.word ci sz V.length).at_, false) :: gd)) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).reqs := fun hg =>
    ap_quiet b (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz
      (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2 hfb
      (by rw [evalFrom_len, evalFrom_len]) (List.cons_ne_nil _ _)
      ((hg.mono (by rw [evalFrom_len, evalFrom_len]; omega)).cons false hcA.1)
  let mask := List.zipWith (· && ·) (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).fit (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).fit
  have key : ∃ (Ws : List Nat) (avs : List (Array Nat)) (xs : Option (List Nat)),
      ((ites (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).ws (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).ws).map fun nd => (Kernel.evalNode μ cd (Kernel.loopsBelow μ cd Bs N) env (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 nd).1) = Ws ∧
      ((aites (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).as (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).as).map fun nd => (Kernel.evalNode μ cd (Kernel.loopsBelow μ cd Bs N) env (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 nd).2) =
        avs.map Array.toList ∧
      Ws.length = nF ks ∧ avs.length = nT ks ∧ (∀ x, x ∈ avs → x.size < W) ∧ WordsFit mask Ws ∧
      (GdOn gd V → (∀ (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → Except (List Nat) α),
        Ap.run μ cd F (.join t a b ks at_ rest) ctx ac r α K =
          match xs with
          | some d => .error d
          | none => rest.run μ cd F (bindL ks at_ Ws avs (ctx, ac)).1 (bindL ks at_ Ws avs (ctx, ac)).2 r α K) ∧
        ∀ (Vf : List Nat) (Af : List (List Nat)), (∀ i, i < (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1.length → nth Vf i = nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 i) →
          ∀ y, thenF (failsA (Kernel.loopsBelow μ cd Bs N) Vf Af (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).reqs) (thenF (failsA (Kernel.loopsBelow μ cd Bs N) Vf Af (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).reqs) y) = thenF xs y) := by
    haveI := t.dec μ cd ctx r
    by_cases hh : t.holds μ cd ctx r
    · have hnz : nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (ecomp t.word ci sz V.length).at_ ≠ 0 := fun h0 => hwd.1 (hc3.2.symm.trans h0) hh
      refine ⟨wds μ cd a.rets ca r, ads a.rets aa, failsA (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2 (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).reqs,
        hiv.trans (if_neg hnz), hav.trans (if_neg hnz),
        (wds_len ca r a.rets).trans (congrArg nF hka), (ads_len aa a.rets).trans (congrArg nT hka), ha3.2.2.2.2, WordsFit.both (.inl fitA),
        fun hG => ⟨fun α K => ?_, fun Vf Af hp y => ?_⟩⟩
      · have hGa : GdOn (((ecomp t.word ci sz V.length).at_, true) :: gd) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 :=
          GdOn.cons true (hG.ev _ _) he.1 (bne_pos fun h0 => hwd.1 (he.2.symm.trans h0) hh)
        simp only [Ap.run, if_pos hh]
        rw [ha1 hGa]
        simp only [bindS, (packV_parts' hka ca aa r).1, (packV_parts' hka ca aa r).2]
      · have qb := hqb hG.1
        rw [gdOn_miss false gd (bne_pos fun h0 => hwd.1 (hcA.2.symm.trans h0) hh)] at qb
        rw [(hqa hG.1).same (Kernel.loopsBelow μ cd Bs N) (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2 Af (fun i hi =>
            (hp i (by rw [evalFrom_len]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))).trans
              (Kernel.evalFrom_prefix μ cd (Kernel.loopsBelow μ cd Bs N) env _ _ _ i hi)),
          qb.none (Kernel.loopsBelow μ cd Bs N) Af hp]
        rfl
    · have hz : nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (ecomp t.word ci sz V.length).at_ = 0 := hc3.2.trans (hwd.2 hh)
      refine ⟨wds μ cd b.rets cb r, ads b.rets ab, failsA (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).reqs,
        hiv.trans (if_pos hz), hav.trans (if_pos hz),
        (wds_len cb r b.rets).trans (congrArg nF hkb), (ads_len ab b.rets).trans (congrArg nT hkb), hb2.2.2.2.2, WordsFit.both (.inr fitB),
        fun hG => ⟨fun α K => ?_, fun Vf Af hp y => ?_⟩⟩
      · have hGb : GdOn (((ecomp t.word ci sz V.length).at_, false) :: gd) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 :=
          GdOn.cons false ((hG.ev _ _).ev _ _) hcA.1 (bne_zero (hcA.2.trans (hwd.2 hh)))
        simp only [Ap.run, if_neg hh]
        rw [hb1 hGb]
        simp only [bindS, (packV_parts' hkb cb ab r).1, (packV_parts' hkb cb ab r).2]
      · have qa := hqa hG.1
        rw [gdOn_miss true gd (bne_zero (he.2.trans (hwd.2 hh)))] at qa
        rw [(qa.ev _ _).none (Kernel.loopsBelow μ cd Bs N) Af hp, (hqb hG.1).same (Kernel.loopsBelow μ cd Bs N) (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 Af hp]
        rfl
  obtain ⟨Ws, avs, xs, kiv, kav, hw, ha, hs, hfit, e1⟩ := key
  rw [evalFrom_append, evalFrom_append, evalFrom_append, evalFrom_append, hblk, kiv, kav]
  obtain ⟨c', a', g1, g2⟩ := sound_tail rest ih ks at_ [] (gd := gd) (top := top) (cnt := cnt) (B := B) (tp := tp)
    (nb := nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length + (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).bodies.length) (ci := ci) (ai := ai) (sz := sz) (N := N) (env := env) (r := r)
    (V := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2) (ctx := ctx) (ac := ac)
    (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length + (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes.length) Ws
    ((aites (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).as (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).as).map fun nd => (Kernel.evalNode μ cd (Kernel.loopsBelow μ cd Bs N) env (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 nd).1)
    ((ites (ecomp t.word ci sz V.length).at_ (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).ws (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).ws).map fun nd => (Kernel.evalNode μ cd (Kernel.loopsBelow μ cd Bs N) env (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp t.word ci sz V.length).nodes V A).2).2).2 nd).2) avs
    (by simp only [evalFrom_len]) hl3 hw ha
    (by rw [List.length_map, ites_len _ _ _ (hwa.trans hwb.symm), hwa, hw])
    (by rw [List.length_map, aites_len _ _ _ (haa.trans hab.symm), haa, ha]) hs ht3 hat3 hb hc hle hsz mask (fun _ => hfit) hf
    (hK.mono (by omega))
    (fun j Bd h => by
      have := hB ((a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length + ((b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).bodies.length + j)) Bd (by rw [bodyAt_right, bodyAt_right]; exact h)
      rw [show nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length + (b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).bodies.length + j =
        nb + ((a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length + ((b.comp fm (((ecomp t.word ci sz V.length).at_, false) :: gd) false cnt B tp (nb + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).bodies.length) ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length + (a.comp fm (((ecomp t.word ci sz V.length).at_, true) :: gd) false cnt B tp nb ci ai sz (V.length + (ecomp t.word ci sz V.length).nodes.length)).nodes.length)).bodies.length + j)) by omega]
      exact this)
    (by simp only [mask, Nat.add_assoc, List.length_nil, Nat.add_zero] at hN ⊢; exact hN)
  refine ⟨c', a', fun hG α K => ?_, fun h => g2 (h.imp id fun h' => ?_)⟩
  · obtain ⟨e1, e2⟩ := e1 hG
    rw [failsA_append, failsA_append, e2 _ _ (fun i hi => nth_ev_app _ _ _ _ _ i hi)]
    refine (e1 α K).trans ?_
    cases xs with
    | none => exact g1 ((((hG.ev _ _).ev _ _).ev _ _).app _) α K
    | some d => rfl
  · rw [failsA_append, failsA_append] at h'
    exact thenF_right (thenF_right h')

theorem map_nth_all (l : List Nat) : (List.range' 0 l.length).map (nth l) = l := by
  have := map_nth_range l [] []
  rw [List.append_nil, List.nil_append, List.length_nil] at this
  exact this

theorem map_anth_all (l : List (List Nat)) : (List.range' 0 l.length).map (Kernel.anth l) = l := by
  have := map_anth_range l [] []
  rw [List.append_nil, List.nil_append, List.length_nil] at this
  exact this

section
variable {L : Kernel.Loops} {env : Kernel.Env}

/-- The nodes of what a loop or a call leaves: one for each word, then
    one for each array. -/
theorem out_block {V : List Nat} {A : List (List Nat)} (hl : V.length = A.length) (mk : Kernel.Out → Kernel.Node)
    (e : Kernel.Ended) (ws : List Nat) (avs : List (Array Nat)) (nW nA : Nat) (hw : ws.length = nW)
    (ha : avs.length = nA) (hew : ∀ j, j < nW → nth e.words j = nth ws j)
    (hea : ∀ j, j < nA → Kernel.anth e.arrs j = Kernel.anth (avs.map Array.toList) j)
    (hr : ∀ o, Kernel.ReadsBelow V.length (mk o))
    (hv : ∀ o, Kernel.evalNode μ cd L env V A (mk o) = Kernel.outOf μ e o) :
    Kernel.evalFrom μ cd L env
        ((List.range' 0 nW).map (fun j => mk (.word j)) ++ (List.range' 0 nA).map (fun j => mk (.arr j))) V A =
      (V ++ (ws ++ (List.range' 0 nA).map fun _ => 0),
        A ++ ((List.range' 0 nW).map (fun _ => []) ++ avs.map Array.toList)) := by
  subst hw; subst ha
  have e1 : ((List.range' 0 ws.length).map fun j => mk (.word j)).map
      (fun nd => (Kernel.evalNode μ cd L env V A nd).1) = ws := by
    rw [List.map_map]
    exact (List.map_congr_left fun j hj => show (Kernel.evalNode μ cd L env V A (mk (.word j))).1 = nth ws j by
      rw [hv]; exact hew j (by have := (List.mem_range'_1.1 hj).2; omega)).trans (map_nth_all ws)
  have e2 : ((List.range' 0 avs.length).map fun j => mk (.arr j)).map
      (fun nd => (Kernel.evalNode μ cd L env V A nd).1) = (List.range' 0 avs.length).map fun _ => 0 := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => show (Kernel.evalNode μ cd L env V A (mk (.arr j))).1 = 0 by rw [hv]; rfl
  have e3 : ((List.range' 0 ws.length).map fun j => mk (.word j)).map
      (fun nd => (Kernel.evalNode μ cd L env V A nd).2) = (List.range' 0 ws.length).map fun _ => [] := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => show (Kernel.evalNode μ cd L env V A (mk (.word j))).2 = [] by rw [hv]; rfl
  have e4 : ((List.range' 0 avs.length).map fun j => mk (.arr j)).map
      (fun nd => (Kernel.evalNode μ cd L env V A nd).2) = avs.map Array.toList := by
    rw [List.map_map]
    have h4 := map_anth_all (avs.map Array.toList)
    rw [List.length_map] at h4
    exact (List.map_congr_left fun j hj =>
      show (Kernel.evalNode μ cd L env V A (mk (.arr j))).2 = Kernel.anth (avs.map Array.toList) j by
        rw [hv]; exact hea j (by have := (List.mem_range'_1.1 hj).2; omega)).trans h4
  rw [ev_block0 V A hl _ (fun nd hnd => (List.mem_append.1 hnd).elim
      (fun h => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact hr _)
      (fun h => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; exact hr _)),
    List.map_append, List.map_append, e1, e2, e3, e4]

end

theorem sound_call (g : Nat) (args : List Val) (ks : List Bool) (at_ : Nat) (rest : Ap)
    (ih : Sound μ cd Bs F fm rest) : Sound μ cd Bs F fm (.call g args ks at_ rest) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  simp only [Ap.comp] at hok hB hN ⊢
  cases hg : fnAt fm g with
  | none => rw [hg] at hok; exact absurd hok Bool.false_ne_true
  | some q =>
    obtain ⟨b, pk, rk, mask⟩ := q
    simp only [hg, Bool.and_eq_true, decide_eq_true_eq] at hok hB hN ⊢
    obtain ⟨⟨⟨⟨hle, hra⟩, hkp⟩, hkr⟩, hf⟩ := hok
    subst hkr
    have ho := vcomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) hsz args V A ctx ci ac ai hl ht hat hra
    have hl1 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp args ci ai sz V.length).nodes V A hl
    obtain ⟨hb', hk⟩ := hK g b pk ks mask hg
    obtain ⟨s, hF, hfit, hcall, hss⟩ := hk N (by omega) (wds μ cd args ctx r) (ads args ac)
      ((wds_len ctx r args).trans (congrArg nF hkp)) ((ads_len ac args).trans (congrArg nT hkp)) ho.2.2.2.2
    have hblk := out_block (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) hl1
      (fun o => Kernel.Node.call b (vcomp args ci ai sz V.length).ws (vcomp args ci ai sz V.length).as o) (.done ⟨wordsOf ks s, (arrsOf ks s).map Array.toList⟩)
      (wordsOf ks s) (arrsOf ks s) (nF ks) (nT ks) (wordsOf_len ks s) (arrsOf_len ks s) (fun _ _ => rfl)
      (fun _ _ => rfl)
      (fun o => ⟨allBelow_of _ ho.2.2.1, allBelow_of _ fun i hi => by rw [hl1]; exact ho.2.2.2.1 i hi⟩)
      (fun o => by
        show Kernel.outOf μ ((Kernel.loopsBelow μ cd Bs N).called b ⟨(vcomp args ci ai sz V.length).ws.map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp args ci ai sz V.length).nodes V A).1), (vcomp args ci ai sz V.length).as.map (Kernel.anth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp args ci ai sz V.length).nodes V A).2)⟩) o = _
        rw [ho.1, ho.2.1, hcall])
    rw [evalFrom_append, evalFrom_append, hblk]
    obtain ⟨c', a', g1, g2⟩ := sound_tail rest ih ks at_ [] (gd := gd) (top := top) (cnt := cnt) (B := B) (tp := tp)
      (nb := nb) (ci := ci) (ai := ai) (sz := sz) (N := N) (env := env) (r := r)
      (V := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp args ci ai sz V.length).nodes V A).1) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp args ci ai sz V.length).nodes V A).2) (ctx := ctx) (ac := ac)
      (V.length + (vcomp args ci ai sz V.length).nodes.length) (wordsOf ks s) ((List.range' 0 (nT ks)).map fun _ => 0)
      ((List.range' 0 (nF ks)).map fun _ => []) (arrsOf ks s)
      (evalFrom_len _ _ _) hl1 (wordsOf_len ks s) (arrsOf_len ks s)
      (by rw [List.length_map, List.length_range', wordsOf_len])
      (by rw [List.length_map, List.length_range', arrsOf_len]) hss (ht.ev _) (hat.ev hl _) hb hc hle hsz mask (fun _ => hfit) hf hK hB hN
    refine ⟨c', a', fun hG α K => Eq.trans ?_ (g1 ((hG.ev _ _).app _) α K), g2⟩
    show Except.bind (F g ks (wds μ cd args ctx r) (ads args ac)) _ = _
    rw [hF]; rfl

/-! ### A body of its own: a turn of a `for`, a function -/

theorem prelude_ev {L : Kernel.Loops} (env : Kernel.Env) (ws : List Nat) (as : List (List Nat)) (nW nA : Nat)
    (hw : ws.length = nW) (ha : as.length = nA) (hew : ∀ j, j < nW → env.word j = nth ws j)
    (hea : ∀ j, env.arr j = Kernel.anth as j) :
    Kernel.evalFrom μ cd L env (prelude nW nA) [] [] =
      (ws ++ List.map (fun _ => 0) (List.range' 0 nA), List.map (fun _ => ([] : List Nat)) (List.range' 0 nW) ++ as) := by
  subst hw; subst ha
  have h := ev_block0 (μ := μ) (cd := cd) (L := L) (env := env) [] [] rfl (prelude ws.length as.length)
    (fun nd hnd => (List.mem_append.1 hnd).elim
      (fun h => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; trivial)
      (fun h => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 h; trivial))
  rw [h]
  unfold prelude
  simp only [List.map_append, List.map_map]
  have e1 : (List.range' 0 ws.length).map
      ((fun nd => (Kernel.evalNode μ cd L env [] [] nd).1) ∘ Kernel.Node.wvar) = ws :=
    (List.map_congr_left fun j hj => show env.word j = nth ws j from
      hew j (by have := (List.mem_range'_1.1 hj).2; omega)).trans (map_nth_all ws)
  have e2 : (List.range' 0 as.length).map
      ((fun nd => (Kernel.evalNode μ cd L env [] [] nd).1) ∘ Kernel.Node.avar) =
        (List.range' 0 as.length).map fun _ => 0 := List.map_congr_left fun _ _ => rfl
  have e3 : (List.range' 0 ws.length).map
      ((fun nd => (Kernel.evalNode μ cd L env [] [] nd).2) ∘ Kernel.Node.wvar) =
        (List.range' 0 ws.length).map fun _ => [] := List.map_congr_left fun _ _ => rfl
  have e4 : (List.range' 0 as.length).map
      ((fun nd => (Kernel.evalNode μ cd L env [] [] nd).2) ∘ Kernel.Node.avar) = as :=
    (List.map_congr_left fun j _ => show env.arr j = Kernel.anth as j from hea j).trans (map_anth_all as)
  rw [e1, e2, e3, e4]; rfl

theorem vcomp_arrs {A : List (List Nat)} {ac : Trie (Array Nat)} {ai : Trie Nat} (hat : ATied A ac ai) (ci : Trie Nat)
    (sz n : Nat) : ∀ (ca : List Nat), (vcomp (ca.map .a) ci ai sz n).ok = true →
      (vcomp (ca.map .a) ci ai sz n).as.map (Kernel.anth A) = (ca.map (aval ac)).map Array.toList ∧
      (∀ i, i ∈ (vcomp (ca.map .a) ci ai sz n).as → i < A.length) ∧ (∀ x, x ∈ ca.map (aval ac) → x.size < W)
  | [], _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | j :: ca, hok => by
      have ih := vcomp_arrs hat ci sz n ca
      simp only [List.map, vcomp] at hok ih ⊢
      cases hj : ai.get j with
      | none => rw [hj] at hok; exact absurd hok Bool.false_ne_true
      | some i =>
        simp only [hj] at hok ⊢
        obtain ⟨h1, h2, h3⟩ := ih hok
        obtain ⟨g1, g2, g3⟩ := hat j i hj
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.map, h1, g2]
        · intro x hx
          cases List.mem_cons.1 hx with
          | inl h => rw [h]; exact g1
          | inr h => exact h2 x h
        · intro x hx
          cases List.mem_cons.1 hx with
          | inl h => rw [h]; exact g3
          | inr h => exact h3 x h

theorem wds_w (c : Trie Nat) (r : Nat) : ∀ es : List E, wds μ cd (es.map .w) c r = denOuts μ cd es c r
  | [] => rfl
  | e :: es => by simp only [List.map, wds, denOuts, wds_w c r es]

theorem bindL_above : ∀ (ks : List Bool) (d : Nat) (ws : List Nat) (as : List (Array Nat))
    (p : Trie Nat × Trie (Array Nat)) (x : Nat), d + ks.length ≤ x → (bindL ks d ws as p).1.get x = p.1.get x
  | [], _, _, _, _, _, _ => rfl
  | false :: ks, d, ws, as, p, x, h => by
      rw [bindL_word, bindL_above ks (d + 1) ws.tail as _ x (by simp only [List.length_cons] at h; omega)]
      exact Trie.get_put_other _ _ _ _ _ (by simp only [List.length_cons] at h; omega)
  | true :: ks, d, ws, as, p, x, h => by
      rw [bindL, bindL_above ks (d + 1) ws as.tail _ x (by simp only [List.length_cons] at h; omega)]

/-- A body run on its parameters: its state, then what it takes from
    outside, words and arrays. It does what its requirements say, and
    its nodes have what it gives. -/
theorem frame_ok (body : Ap) (ihb : Sound μ cd Bs F fm body) (ks : List Bool) (nc na : Nat) (cnt' : Option Nat) (top : Bool) (FB : Trie Nat)
    (nb N : Nat) (env : Kernel.Env) (t : Nat) (sw : List Nat) (sa : List (Array Nat)) (cwv : List Nat)
    (cav : List (Array Nat)) (hsw : sw.length = nF ks) (hsa : sa.length = nT ks) (hcw : cwv.length = nc)
    (hca : cav.length = na) (hss : ∀ x, x ∈ sa → x.size < W) (hcs : ∀ x, x ∈ cav → x.size < W)
    (henv : ∀ j, j < nF ks + nc → env.word j = nth (sw ++ cwv) j) (hsz : env.word (nF ks + nc) = t)
    (harr : ∀ j, env.arr j = Kernel.anth (sa.map Array.toList ++ cav.map Array.toList) j)
    (hok : (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ok = true) (hK : KnownAt μ cd Bs F fm nb)
    (hB : ∀ j Bd, Kernel.bodyAt (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies j = some Bd → Kernel.bodyAt Bs (nb + j) = some Bd)
    (hN : nb + (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length ≤ N)
    (hfit : Inv FB (ks.length + nc + na) (bindL ks 0 sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1)
    (hc : CntInv cnt' (ks.length + nc + na) (bindL ks 0 sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 t) :
    ∃ (c' : Trie Nat) (a' : Trie (Array Nat)) (xs : Option (List Nat)),
      xs = failsA (Kernel.loopsBelow μ cd Bs N) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).2 (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs ∧
      (∀ (α : Type) (K : List Val → Trie Nat → Trie (Array Nat) → Except (List Nat) α),
        body.run μ cd F (bindL ks 0 sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 t α K =
          match xs with
          | some d => .error d
          | none => K body.rets c' a') ∧
      (xs = none → WordsFit (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).fit (wds μ cd body.rets c' t) ∧
        Outs (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).2 (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as (wds μ cd body.rets c' t) (ads body.rets a')) ∧
      (List.range' (nF ks) nc).map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1) = cwv ∧
      (List.range' (nF ks + nc + nT ks) na).map (Kernel.anth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).2) = cav.map Array.toList := by
  have hpre := prelude_ev (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) env (sw ++ cwv)
    (sa.map Array.toList ++ cav.map Array.toList) (nF ks + nc) (nT ks + na) (by rw [List.length_append, hsw, hcw])
    (by rw [List.length_append, List.length_map, List.length_map, hsa, hca]) henv harr
  rw [evalFrom_append, hpre]
  have hlP1 : ((sw ++ cwv) ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na)))).length = nF ks + nc + (nT ks + na) := by
    simp only [List.length_append, List.length_map, List.length_range', hsw, hcw]
  have hlP2 : ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ (sa.map Array.toList ++ cav.map Array.toList)).length = nF ks + nc + (nT ks + na) := by
    simp only [List.length_append, List.length_map, List.length_range', hsa, hca]
  have hA1 : (List.range' 0 (nF ks)).map (nth ((sw ++ cwv) ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na))))) = sw := by
    have := map_nth_range sw [] (cwv ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na))))
    rw [hsw, List.nil_append, List.length_nil, ← List.append_assoc] at this
    exact this
  have hA2 : (List.range' (nF ks) nc).map (nth ((sw ++ cwv) ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na))))) = cwv := by
    have := map_nth_range cwv sw (List.map (fun _ => 0) (List.range' 0 (nT ks + na)))
    rw [hsw, hcw, ← List.append_assoc] at this
    exact this
  have hA3 : (List.range' (nF ks + nc) (nT ks)).map (Kernel.anth ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ (sa.map Array.toList ++ cav.map Array.toList))) = sa.map Array.toList := by
    have := map_anth_range (sa.map Array.toList) (List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) (cav.map Array.toList)
    rw [List.length_map, List.length_map, List.length_range', hsa] at this
    exact this
  have hA4 : (List.range' (nF ks + nc + nT ks) na).map (Kernel.anth ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ (sa.map Array.toList ++ cav.map Array.toList))) = cav.map Array.toList := by
    have := map_anth_range (cav.map Array.toList) ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ sa.map Array.toList) []
    rw [List.append_nil, List.length_append, List.length_map, List.length_map, List.length_map, List.length_range',
      hsa, hca, List.append_assoc] at this
    exact this
  have hb2 : ∀ i, i ∈ List.range' (nF ks) nc → i < ((sw ++ cwv) ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na)))).length := fun i hi => by
    rw [hlP1]; have := (List.mem_range'_1.1 hi).2; omega
  have hb4 : ∀ i, i ∈ List.range' (nF ks + nc + nT ks) na → i < ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ (sa.map Array.toList ++ cav.map Array.toList)).length := fun i hi => by
    rw [hlP2]; have := (List.mem_range'_1.1 hi).2; omega
  have houts : Outs ((sw ++ cwv) ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na)))) ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ (sa.map Array.toList ++ cav.map Array.toList)) (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) sw sa :=
    ⟨hA1, hA3, fun i hi => by rw [hlP1]; have := (List.mem_range'_1.1 hi).2; omega,
      fun i hi => by rw [hlP2]; have := (List.mem_range'_1.1 hi).2; omega, hss⟩
  obtain ⟨g1, g2⟩ := bind_tied ks 0 _ _ sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)
    (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))
    houts hsw hsa (puts_tied cwv _ ks.length .nil .nil (Tied.nil _) hA2 hb2)
    (aputs_tied cav _ (ks.length + nc) .nil .nil (fun k i hk => by simp [Trie.get] at hk) hA4 hb4 hcs)
  have ih := ihb [] top cnt' FB (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) N env t ((sw ++ cwv) ++ (List.map (fun _ => 0) (List.range' 0 (nT ks + na)))) ((List.map (fun _ => ([] : List Nat)) (List.range' 0 (nF ks + nc))) ++ (sa.map Array.toList ++ cav.map Array.toList)) (bindL ks 0 sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 sw sa (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2
  rw [hlP1] at ih
  obtain ⟨c', a', h1, h2⟩ := ih hok hK hB hN hsz hlP2.symm g1 g2 hfit hc
  refine ⟨c', a', _, rfl, fun α K => h1 (GdOn.nil _) α K, fun h => h2 (Or.inr h), ?_, ?_⟩
  · exact (List.map_congr_left fun i hi => Kernel.evalFrom_prefix μ cd _ env _ _ _ i (hb2 i hi)).trans hA2
  · exact (List.map_congr_left fun i hi => Kernel.evalFrom_aprefix μ cd _ env _ _ _ i (hb4 i hi)).trans hA4

/-- A `for`'s state as its body of the kernel has it: its words, then
    the words taken from outside; its arrays, then those taken. -/
def stA (ks : List Bool) (cwv : List Nat) (cav : List (Array Nat)) (s : StK ks) : Kernel.St :=
  ⟨wordsOf ks s ++ cwv, (arrsOf ks s).map Array.toList ++ cav.map Array.toList⟩

theorem loopExc_go {ε σ : Type} (f : Nat → σ → Except ε (ForInStep σ)) (r : Nat) (s s' : σ)
    (h : f (r + 1) s = .ok (.yield s')) : loopExc f (r + 1) s = loopExc f r s' := by
  simp only [loopExc, h]

theorem loopExc_end {ε σ : Type} (f : Nat → σ → Except ε (ForInStep σ)) (r : Nat) (s s' : σ)
    (h : f (r + 1) s = .ok (.done s')) : loopExc f (r + 1) s = .ok s' := by
  simp only [loopExc, h]

/-- A turn none of whose requirements fails: it goes on or stops as the
    word `flag` says. -/
theorem turn_step (inner : Kernel.Loops) (B : Kernel.Body) (t : Nat) (σ : Kernel.St) (n : Nat)
    (hn : B.next.length = n)
    (hr : Kernel.firstFailure inner B.nodes (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).1
      (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).2 B.requires = none)
    (σ' : Kernel.St) (flag : Nat)
    (hσ : (⟨B.next.map (nth (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).1),
      B.anext.map (Kernel.anth (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).2)⟩ : Kernel.St) = σ')
    (hs0 : B.stop = none → flag = 0)
    (hs1 : ∀ s, B.stop = some s → nth (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).1 s = flag) :
    Kernel.turn μ cd inner B t σ = if flag = 0 then .go σ' else .stop σ' := by
  subst hn; subst hσ
  unfold Kernel.turn
  simp only [hr]
  cases hst : B.stop with
  | none => rw [if_pos (hs0 hst)]
  | some s => rw [← hs1 s hst]

/-- A turn one of whose requirements fails. -/
theorem turn_fail (inner : Kernel.Loops) (B : Kernel.Body) (t : Nat) (σ : Kernel.St) (n : Nat)
    (hn : B.next.length = n) (d : List Nat)
    (hr : Kernel.firstFailure inner B.nodes (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).1
      (Kernel.eval μ cd inner (Kernel.loopEnv n σ t) B.nodes).2 B.requires = some d) :
    Kernel.turn μ cd inner B t σ = .fail d := by
  subst hn
  unfold Kernel.turn
  simp only [hr]

theorem loopExc_fail {ε σ : Type} (f : Nat → σ → Except ε (ForInStep σ)) (r : Nat) (s : σ) (e : ε)
    (h : f (r + 1) s = .error e) : loopExc f (r + 1) s = .error e := by
  simp only [loopExc, h]

/-- In a turn the turns left do not pass the count, where the body has
    the count as the last word it takes. -/
theorem turn_cnt (count : E) (cw : List E) (wc : Bool) (ks : List Bool) (na : Nat) (ctx : Trie Nat) (r t : Nat)
    (sw : List Nat) (sa : List (Array Nat)) (q : Trie (Array Nat))
    (hwc : wc = true → count.den μ cd ctx r < W) (ht : t ≤ count.den μ cd ctx r) :
    CntInv (cond wc (some (ks.length + cw.length)) none) (ks.length + (cwAll count cw wc).length + na)
      (bindL ks 0 sw sa (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) ctx r), q)).1 t := by
  intro x hx
  cases wc with
  | false => cases hx
  | true =>
    have hx : ks.length + cw.length = x := Option.some.inj hx
    subst hx
    have hv : val (bindL ks 0 sw sa (puts .nil ks.length (denOuts μ cd (cwAll count cw true) ctx r), q)).1
        (ks.length + cw.length) = count.den μ cd ctx r := by
      unfold val
      rw [bindL_above ks 0 _ _ _ _ (by omega), get_puts,
        if_pos ⟨Nat.le_add_right _ _, by
          simp only [cwAll, cond_true, denOuts_length, List.length_append, List.length_singleton]; omega⟩]
      show nth (denOuts μ cd (cw ++ [count]) ctx r) (ks.length + cw.length - ks.length) = _
      rw [Nat.add_sub_cancel_left, denOuts_append, ← denOuts_length μ cd cw ctx r]
      exact nth_snoc _ _
    rw [hv]
    exact ⟨by simp only [cwAll, cond_true, List.length_append, List.length_singleton]; omega, ht, hwc rfl⟩

theorem captureB_ok {B : Trie Nat} {tp : Nat} {c x : Trie Nat} (hb : Inv B tp c) (r : Nat) :
    ∀ (es : List E) (d : Nat) (C : Trie Nat), Inv C d x →
    (∀ j, j < es.length → x.get (d+j) = some (nth (denOuts μ cd es c r) j)) →
    Inv (captureB B es d C) (d + es.length) x
  | [], _, _, h, _ => h
  | e :: es, d, C, h, hx => by
    rw [captureB, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm d es.length 1]
    apply captureB_ok hb r es
    · have hv : val x d = e.den μ cd c r := by
        have := hx 0 (by simp)
        simp only [Nat.add_zero, denOuts, nth] at this
        simp [val, this]
      cases he : e.hi B with
      | none => exact h.ext (Ext.refl _ _) (Nat.le_succ _)
      | some b =>
        intro n y hn
        simp only [bput] at hn
        by_cases eq : n = d
        · subst n
          rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self _)] at hn
          cases hn
          exact ⟨Nat.lt_succ_self _, hv ▸ hi_sound μ cd r hb e _ he⟩
        · rw [Trie.get_put_other _ _ _ _ _ (by omega)] at hn
          exact (h.ext (Ext.refl _ _) (Nat.le_succ _)) n y hn
    · intro j hj
      rw [show d + 1 + j = d + (j+1) by omega]
      exact hx (j+1) (by simpa using hj)

def FrameInv (k : Nat) (vs : List Nat) (add : Trie Nat → Trie Nat) : Prop :=
  ∀ {C x}, Inv C k x → (∀ j, j < vs.length → x.get (k+j) = some (nth vs j)) →
    Inv (add C) (k + vs.length) x

theorem loop_turn (body : Ap) (ihb : Sound μ cd Bs F fm body) (ks : List Bool) (nc na : Nat) (cnt' : Option Nat) (on : List Bool)
    (nb : Nat) (cwv : List Nat) (cav : List (Array Nat)) (hcw : cwv.length = nc) (hca : cav.length = na)
    (add : Trie Nat → Trie Nat) (ha : FrameInv ks.length cwv add) (hcs : ∀ x, x ∈ cav → x.size < W) (hok : (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ok = true) (hK : KnownAt μ cd Bs F fm nb)
    (hB : ∀ j Bd, Kernel.bodyAt (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies j = some Bd → Kernel.bodyAt Bs (nb + j) = some Bd)
    (hnz : ransOk (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs = true) (hlen : (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail.length = nF ks) (hkb : kinds body.rets = false :: ks) (t : Nat) (s : StK ks)
    (hw : on ≠ [] → WordsFit on (wordsOf ks s))
    (hss : ∀ x, x ∈ arrsOf ks s → x.size < W) (hc : CntInv cnt' (ks.length + nc + na) (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 t) :
    (∃ (flag : Nat) (s' : StK ks),
      body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 t (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 t) =
        .ok (stepOf flag s') ∧
      Kernel.turn μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (⟨prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0))⟩ : Kernel.Body) t (stA ks cwv cav s) =
        (if flag = 0 then .go (stA ks cwv cav s') else .stop (stA ks cwv cav s')) ∧
      ∀ x, x ∈ arrsOf ks s' → x.size < W) ∨
    ∃ d : List Nat,
      body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 t (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 t) =
        .error d ∧
      Kernel.turn μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (⟨prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0))⟩ : Kernel.Body) t (stA ks cwv cav s) =
        .fail d ∧
      (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.isEmpty = false := by
  obtain ⟨c', a', xs, hxs, hrun, houts, hcwv, hcav⟩ := frame_ok body ihb ks nc na cnt' true (add (withFit on ks 0 .nil)) nb (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)
    (Kernel.loopEnv (nF ks + nc) (stA ks cwv cav s) t) t (wordsOf ks s) (arrsOf ks s) cwv cav (wordsOf_len ks s) (arrsOf_len ks s) hcw hca hss hcs
    (fun j hj => if_neg (Nat.ne_of_lt hj)) (if_pos rfl) (fun j => rfl) hok hK hB (Nat.le_refl _)
    (by
      apply Inv.ext _ (Ext.refl (ks.length + cwv.length) _) (by omega)
      apply ha
      · simpa only [Nat.zero_add] using (withFit_ok (ks := ks) (as := arrsOf ks s)
          (c := puts .nil ks.length cwv) (ac := aputs .nil (ks.length + nc) cav)
          (Inv.nil 0 _) (Nat.le_refl 0) hw)
      · intro j hj
        rw [bindL_above _ _ _ _ _ _ (by omega), get_puts, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]) hc
  cases hrets : body.rets with
  | nil => rw [hrets] at hkb; cases hkb
  | cons v vs =>
    cases v with
    | a j => rw [hrets] at hkb; cases hkb
    | w e =>
      rw [hrets] at hkb houts hrun
      cases xs with
      | some d =>
        refine Or.inr ⟨d, hrun _ _, ?_, failsA_some hxs.symm⟩
        rw [← hrets]
        refine turn_fail (μ := μ) (cd := cd) (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (⟨prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0))⟩ : Kernel.Body) t (stA ks cwv cav s) (nF ks + nc) ?_ d
          ((firstFailure_rans _ _ _ _ _ hnz).trans hxs.symm)
        show ((body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc).length = nF ks + nc
        rw [List.length_append, List.length_range', hlen]
      | none =>
        have houts := (houts rfl).2
        have hkb' : false :: kinds vs = false :: ks := hkb
        have hkv : kinds vs = ks := (List.cons.inj hkb').2
        have hp := packV_parts' (μ := μ) (cd := cd) hkv c' a' t
        have ho1 : (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (Kernel.loopEnv (nF ks + nc) (stA ks cwv cav s) t) (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1) = e.den μ cd c' t :: wds μ cd vs c' t := houts.1
        cases hws : (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws with
        | nil => rw [hws] at ho1; cases ho1
        | cons i is =>
          rw [hws] at ho1
          have ho1' : nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (Kernel.loopEnv (nF ks + nc) (stA ks cwv cav s) t) (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1 i :: is.map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (Kernel.loopEnv (nF ks + nc) (stA ks cwv cav s) t) (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1) = e.den μ cd c' t :: wds μ cd vs c' t := ho1
          obtain ⟨hfl, his⟩ := List.cons.inj ho1'
          have hisl : is.length = nF ks := by
            have := congrArg List.length his
            rw [List.length_map, wds_len, hkv] at this; exact this
          refine Or.inl ⟨e.den μ cd c' t, packV μ cd ks vs c' a' t, hrun _ _, ?_,
            fun x hx => houts.2.2.2.2 x (by rw [hp.2] at hx; exact hx)⟩
          rw [← hws, ← hrets]
          refine turn_step (μ := μ) (cd := cd) (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (⟨prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0))⟩ : Kernel.Body) t (stA ks cwv cav s) (nF ks + nc) ?_
            ((firstFailure_rans _ _ _ _ _ hnz).trans hxs.symm) _ _ ?_ ?_ ?_
          · show ((body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc).length = nF ks + nc
            rw [hws, List.length_append, List.length_range']; exact congrArg (· + nc) hisl
          · show (⟨((body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc).map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (Kernel.loopEnv (nF ks + nc) (stA ks cwv cav s) t) (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).1),
                ((body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na).map (Kernel.anth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (Kernel.loopEnv (nF ks + nc) (stA ks cwv cav s) t) (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) [] []).2)⟩ : Kernel.St) =
              ⟨wordsOf ks (packV μ cd ks vs c' a' t) ++ cwv,
                (arrsOf ks (packV μ cd ks vs c' a' t)).map Array.toList ++ cav.map Array.toList⟩
            rw [List.map_append, List.map_append, hws, List.tail_cons, his, hcwv, houts.2.1, hcav, hp.1, hp.2]; rfl
          · intro h
            have h : cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0)) = none := h
            rw [hrets] at h
            have h : cond e.isZero none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0)) = none := h
            cases hz : e.isZero with
            | true => exact isZero_den μ cd c' t e hz
            | false => rw [hz] at h; cases h
          · intro x h
            have h : cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0)) = some x := h
            rw [hrets] at h
            have h : cond e.isZero none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0)) = some x := h
            cases hz : e.isZero with
            | true => rw [hz] at h; cases h
            | false =>
              rw [hz, hws] at h
              have h' : i = x := Option.some.inj h
              rw [← h']; exact hfl

theorem loop_runs (body : Ap) (ihb : Sound μ cd Bs F fm body) (ks : List Bool) (nc na : Nat) (cnt' : Option Nat) (on : List Bool)
    (nb : Nat) (cwv : List Nat) (cav : List (Array Nat)) (hcw : cwv.length = nc) (hca : cav.length = na)
    (add : Trie Nat → Trie Nat) (ha : FrameInv ks.length cwv add) (hcs : ∀ x, x ∈ cav → x.size < W) (hok : (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ok = true) (hK : KnownAt μ cd Bs F fm nb)
    (hB : ∀ j Bd, Kernel.bodyAt (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies j = some Bd → Kernel.bodyAt Bs (nb + j) = some Bd)
    (hnz : ransOk (prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes) (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs = true) (hlen : (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail.length = nF ks) (hkb : kinds body.rets = false :: ks) (C : Nat)
    (hfits : on ≠ [] → preservesFit ks body on = true)
    (hcnt : ∀ (t : Nat) (s : StK ks), t ≤ C → CntInv cnt' (ks.length + nc + na) (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 t) :
    ∀ (t : Nat) (s : StK ks), t ≤ C → (∀ x, x ∈ arrsOf ks s → x.size < W) → (on ≠ [] → WordsFit on (wordsOf ks s)) →
      (∃ s' : StK ks, loopExc (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 (min t C) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t C))) t s = .ok s' ∧
        Kernel.turns μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (⟨prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0))⟩ : Kernel.Body) t (stA ks cwv cav s) = .done (stA ks cwv cav s') ∧
        (∀ x, x ∈ arrsOf ks s' → x.size < W) ∧ (on ≠ [] → WordsFit on (wordsOf ks s'))) ∨
      ∃ d : List Nat, loopExc (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 (min t C) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t C))) t s = .error d ∧
        Kernel.turns μ cd (Kernel.loopsBelow μ cd Bs (nb + (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).bodies.length)) (⟨prelude (nF ks + nc) (nT ks + na) ++ (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).nodes, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws.tail ++ List.range' (nF ks) nc, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).as ++ List.range' (nF ks + nc + nT ks) na, (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).ws 0))⟩ : Kernel.Body) t (stA ks cwv cav s) = .failed d ∧
        (body.comp fm [] true cnt' (add (withFit on ks 0 .nil)) (ks.length + nc + na) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + nc) (nT ks)) (puts .nil ks.length (List.range' (nF ks) nc), puts .nil (ks.length + nc) (List.range' (nF ks + nc + nT ks) na))).2 (nF ks + nc) (nF ks + nc + (nT ks + na))).reqs.isEmpty = false
  | 0, s, _, hs, hw => Or.inl ⟨s, rfl, rfl, hs, hw⟩
  | t + 1, s, ht, hs, hw => by
      have hmin : min (t + 1) C = t + 1 := Nat.min_eq_left ht
      cases loop_turn body ihb ks nc na cnt' on nb cwv cav hcw hca add ha hcs hok hK hB hnz hlen hkb
        (t + 1) s hw hs (hcnt (t + 1) s ht) with
      | inr hfail =>
        obtain ⟨d, h1, h2, h3⟩ := hfail
        have hf : (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 (min t C) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t C))) (t + 1) s = .error d := by simp only [hmin]; exact h1
        exact Or.inr ⟨d, loopExc_fail _ t s d hf, Kernel.turns_fail μ cd _ _ t _ d h2, h3⟩
      | inl hgo =>
        obtain ⟨flag, s', h1, h2, h3⟩ := hgo
        have hw' : on ≠ [] → WordsFit on (wordsOf ks s') := fun h =>
          fitTurn (c := puts .nil ks.length cwv) (ac := aputs .nil (ks.length + nc) cav) (hw h) (hfits h) h1
        cases flag with
        | zero =>
          have hf : (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 (min t C) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t C))) (t + 1) s = .ok (.yield s') := by simp only [hmin]; exact h1
          cases loop_runs body ihb ks nc na cnt' on nb cwv cav hcw hca add ha hcs hok hK hB hnz hlen hkb C hfits hcnt
            t s' (Nat.le_of_succ_le ht) h3 hw' with
          | inl g =>
            obtain ⟨s'', g1, g2, g3⟩ := g
            exact Or.inl ⟨s'', (loopExc_go _ t s s' hf).trans g1,
              (Kernel.turns_go μ cd _ _ t _ _ (h2.trans (if_pos rfl))).trans g2, g3⟩
          | inr g =>
            obtain ⟨d, g1, g2, g3⟩ := g
            exact Or.inr ⟨d, (loopExc_go _ t s s' hf).trans g1,
              (Kernel.turns_go μ cd _ _ t _ _ (h2.trans (if_pos rfl))).trans g2, g3⟩
        | succ k =>
          have hf : (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length cwv, aputs .nil (ks.length + nc) cav)).2 (min t C) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t C))) (t + 1) s = .ok (.done s') := by simp only [hmin]; exact h1
          exact Or.inl ⟨s', loopExc_end _ t s s' hf,
            Kernel.turns_stop μ cd _ _ t _ _ (h2.trans (if_neg (Nat.succ_ne_zero k))), h3, hw'⟩

theorem sound_loop (count : E) (ks : List Bool) (init : List Val) (cw : List E) (wc : Bool) (ca : List Nat)
    (body : Ap) (at_ : Nat) (rest : Ap) (ihb : Sound μ cd Bs F fm body) (ih : Sound μ cd Bs F fm rest) :
    Sound μ cd Bs F fm (.loop count ks init cw wc ca body at_ rest) := by
  intro gd top cnt B tp nb ci ai sz N env r V A ctx ac hok hK hB hN hsz hl ht hat hb hc
  simp only [Ap.comp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.length_append,
    List.length_cons] at hok hB hN ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hle, hrc⟩, hri⟩, hrw⟩, hra⟩, hfb⟩, ⟨hnz, hlen⟩, hreq⟩, hki⟩, hkb⟩, hwc⟩, hf⟩ := hok
  have he := ecomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) hsz count V A ctx ci hl ht hrc
  have hl1 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A hl
  have ht1 : Tied (WR (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1) ctx ci := ht.ev _
  have hat1 : ATied (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2 ac ai := hat.ev hl _
  have hi := vcomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) hsz init (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2 ctx ci ac ai hl1 ht1 hat1
  rw [evalFrom_len] at hi
  have hi := hi hri
  have hl2 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2 hl1
  have ht2 : Tied (WR (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1) ctx ci := ht1.ev _
  have hat2 : ATied (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2 ac ai := hat1.ev hl1 _
  have hw := vcomp_ok (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) hsz ((cwAll count cw wc).map .w) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2 ctx ci ac ai
    hl2 ht2 hat2
  simp only [evalFrom_len] at hw
  have hw := hw hrw
  have hl3 := Kernel.evalFrom_length μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2 hl2
  have ht3 : Tied (WR (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1) ctx ci := ht2.ev _
  have hat3 : ATied (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).2 ac ai := hat2.ev hl2 _
  have hi3 := Outs.ev (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) hi hl2 (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes
  have hc3 := (he.ev (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2) (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes).ev
    (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2) (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes
  obtain ⟨hra1, hra2, hra3⟩ := vcomp_arrs hat3 ci sz 0 ca hra
  have hcw : (denOuts μ cd (cwAll count cw wc) ctx r).length = (cwAll count cw wc).length := denOuts_length μ cd (cwAll count cw wc) ctx r
  have hca : (List.map (aval ac) ca).length = ca.length := List.length_map _
  have hBD : Kernel.bodyAt Bs (nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length) = some (⟨prelude (nF ks + (cwAll count cw wc).length) (nT ks + ca.length) ++ (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).nodes, (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).ws.tail ++ List.range' (nF ks) (cwAll count cw wc).length, (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).as ++ List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length, (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).reqs.map AReq.req, cond (zeroFlag body.rets) none (some (nth (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).ws 0))⟩ : Kernel.Body) :=
    hB ((body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length + 0) _ (by rw [bodyAt_right]; rfl)
  have hbN : nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length < N := by omega
  have hp0 := packV_parts' (μ := μ) (cd := cd) hki ctx ac r
  have hruns := loop_runs body ihb ks (cwAll count cw wc).length ca.length (cond wc (some (ks.length + cw.length)) none) (fitLoop ks init body B) nb (denOuts μ cd (cwAll count cw wc) ctx r) (List.map (aval ac) ca) hcw hca _ (fun hi hx => by rw [denOuts_length] at hx ⊢; exact captureB_ok hb r _ _ _ hi hx) hra3 hfb hK
    (fun j Bd h => hB j Bd (bodyAt_left _ _ j Bd h)) hnz hlen hkb (count.den μ cd ctx r)
    (fun h => (fitLoop_ok h).1)
    (fun t s htC => turn_cnt count cw wc ks ca.length ctx r t _ _ _
      (fun h => hiBelow_lt hb count (by rw [h] at hwc; exact hwc.elim (fun h0 => absurd h0 (by decide)) id)) htC)
    (count.den μ cd ctx r) (packV μ cd ks init ctx ac r) (Nat.le_refl _) (fun x hx => hi.2.2.2.2 x (by rw [hp0.2] at hx; exact hx))
    (fun h => by rw [hp0.1]; exact fitVals_ok hb r init _ (fitLoop_ok h).2)
  cases hruns with
  | inr hfail =>
    -- a turn fails: the body's requirements are not none, so this is the
    -- top, and the kernel asks of the loop before all that follows
    obtain ⟨d, hloop, hturns, hne⟩ := hfail
    have htop : top = true ∧ gd = [] := hreq.elim
      (fun h0 => by have h1 := (congrArg List.isEmpty h0).symm.trans hne; simp at h1) (fun h0 => h0.1)
    have hT : ((Kernel.loopsBelow μ cd Bs N).turned (nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length) (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1 (ecomp count ci sz V.length).at_)
        ⟨((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).ws ++ (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).ws).map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1), ((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).as ++ (vcomp (ca.map .a) ci ai sz 0).as).map (Kernel.anth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).2)⟩) = .failed d := by
      rw [turned_at μ cd hBD N hbN, hc3.2, List.map_append, List.map_append, hi3.1, hw.1, wds_w, hi3.2.1, hra1]
      have hσ0 : (⟨wds μ cd init ctx r ++ (denOuts μ cd (cwAll count cw wc) ctx r), (ads init ac).map Array.toList ++ (List.map (aval ac) ca).map Array.toList⟩ :
          Kernel.St) = stA ks (denOuts μ cd (cwAll count cw wc) ctx r) (List.map (aval ac) ca) (packV μ cd ks init ctx ac r) := by
        unfold stA; rw [hp0.1, hp0.2]
      rw [hσ0, hturns]
    rw [evalFrom_append, evalFrom_append, evalFrom_append, hne, failsA_ask_failed _ _ hT (Kernel.evalFrom_prefix μ cd _ env _ _ _ _ hc3.1)
      (fun x hx => Kernel.evalFrom_prefix μ cd _ env _ _ _ x ((List.mem_append.1 hx).elim (hi3.2.2.1 x) (hw.2.2.1 x)))
      (fun x hx => Kernel.evalFrom_aprefix μ cd _ env _ _ _ x ((List.mem_append.1 hx).elim (hi3.2.2.2.1 x) (hra2 x)))]
    refine ⟨ctx, ac, fun _ α K => ?_, fun h => h.elim (fun h0 => by rw [htop.1] at h0; cases h0) (fun h0 => by cases h0)⟩
    show Except.bind (loopExc (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) ctx r), aputs .nil (ks.length + (cwAll count cw wc).length) (List.map (aval ac) ca))).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) ctx r), aputs .nil (ks.length + (cwAll count cw wc).length) (List.map (aval ac) ca))).2 (min t (count.den μ cd ctx r)) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t (count.den μ cd ctx r)))) (count.den μ cd ctx r) (packV μ cd ks init ctx ac r)) _ = _
    rw [hloop]; rfl
  | inl hdone =>
    obtain ⟨sF, hloop, hturns, hsF, fitF⟩ := hdone
    have hT : ((Kernel.loopsBelow μ cd Bs N).turned (nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length) (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1 (ecomp count ci sz V.length).at_)
        ⟨((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).ws ++ (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).ws).map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1), ((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).as ++ (vcomp (ca.map .a) ci ai sz 0).as).map (Kernel.anth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).2)⟩) = .done (stA ks (denOuts μ cd (cwAll count cw wc) ctx r) (List.map (aval ac) ca) sF) := by
      rw [turned_at μ cd hBD N hbN, hc3.2, List.map_append, List.map_append, hi3.1, hw.1, wds_w, hi3.2.1, hra1]
      have hσ0 : (⟨wds μ cd init ctx r ++ (denOuts μ cd (cwAll count cw wc) ctx r), (ads init ac).map Array.toList ++ (List.map (aval ac) ca).map Array.toList⟩ :
          Kernel.St) = stA ks (denOuts μ cd (cwAll count cw wc) ctx r) (List.map (aval ac) ca) (packV μ cd ks init ctx ac r) := by
        unfold stA; rw [hp0.1, hp0.2]
      rw [hσ0, hturns]

    let node := (fun o => Kernel.Node.loop (nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length) (ecomp count ci sz V.length).at_ ((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).ws ++ (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).ws) ((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).as ++ (vcomp (ca.map .a) ci ai sz 0).as) o)
    have hblk := out_block (μ := μ) (cd := cd) (L := (Kernel.loopsBelow μ cd Bs N)) (env := env) hl3 node
      (.done (stA ks (denOuts μ cd (cwAll count cw wc) ctx r) (List.map (aval ac) ca) sF)) (wordsOf ks sF) (arrsOf ks sF) (nF ks) (nT ks) (wordsOf_len ks sF)
      (arrsOf_len ks sF)
      (fun j hj => nth_append_left _ _ j (by rw [wordsOf_len]; exact hj))
      (fun j hj => Kernel.anth_append_left _ _ j (by rw [List.length_map, arrsOf_len]; exact hj))
      (fun o => ⟨hc3.1, allBelow_app hi3.2.2.1 hw.2.2.1,
        allBelow_app (fun i hi' => by rw [hl3]; exact hi3.2.2.2.1 i hi') (fun i hi' => by rw [hl3]; exact hra2 i hi')⟩)
      (fun o => by
        show Kernel.outOf μ ((Kernel.loopsBelow μ cd Bs N).turned (nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length) (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1 (ecomp count ci sz V.length).at_)
          ⟨((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).ws ++ (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).ws).map (nth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1), ((vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).as ++ (vcomp (ca.map .a) ci ai sz 0).as).map (Kernel.anth (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).2)⟩) o = _
        rw [turned_at μ cd hBD N hbN, hc3.2, List.map_append, List.map_append, hi3.1, hw.1, wds_w, hi3.2.1, hra1]
        have hσ0 : (⟨wds μ cd init ctx r ++ (denOuts μ cd (cwAll count cw wc) ctx r), (ads init ac).map Array.toList ++ (List.map (aval ac) ca).map Array.toList⟩ :
            Kernel.St) = stA ks (denOuts μ cd (cwAll count cw wc) ctx r) (List.map (aval ac) ca) (packV μ cd ks init ctx ac r) := by
          unfold stA; rw [hp0.1, hp0.2]
        rw [hσ0, hturns])
    rw [evalFrom_append, evalFrom_append, evalFrom_append, evalFrom_append, hblk]
    obtain ⟨c', a', g1, g2⟩ := sound_tail rest ih ks at_ (loopWitness ks node) (gd := gd) (top := top) (cnt := cnt) (B := B) (tp := tp)
      (nb := nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length + 1) (ci := ci) (ai := ai) (sz := sz) (N := N) (env := env) (r := r)
      (V := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).1) (A := (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd Bs N) env (ecomp count ci sz V.length).nodes V A).2).2).2) (ctx := ctx) (ac := ac)
      (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length + (vcomp ((cwAll count cw wc).map .w) ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length + (vcomp init ci ai sz (V.length + (ecomp count ci sz V.length).nodes.length)).nodes.length)).nodes.length) (wordsOf ks sF)
      ((List.range' 0 (nT ks)).map fun _ => 0) ((List.range' 0 (nF ks)).map fun _ => []) (arrsOf ks sF)
      (by simp only [evalFrom_len]) hl3 (wordsOf_len ks sF) (arrsOf_len ks sF)
      (by rw [List.length_map, List.length_range', wordsOf_len])
      (by rw [List.length_map, List.length_range', arrsOf_len]) hsF ht3 hat3 hb hc hle hsz (fitLoop ks init body B) fitF hf
      (hK.mono (by omega))
      (fun j Bd h => by
        have := hB ((body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length + (j + 1)) Bd (by rw [bodyAt_right]; exact h)
        rw [show nb + (body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length + 1 + j = nb + ((body.comp fm [] true (cond wc (some (ks.length + cw.length)) none) (captureB B (cwAll count cw wc) ks.length (withFit (fitLoop ks init body B) ks 0 .nil)) (ks.length + (cwAll count cw wc).length + ca.length) nb (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).1 (bindI ks 0 (List.range' 0 (nF ks)) (List.range' (nF ks + (cwAll count cw wc).length) (nT ks)) (puts .nil ks.length (List.range' (nF ks) (cwAll count cw wc).length), puts .nil (ks.length + (cwAll count cw wc).length) (List.range' (nF ks + (cwAll count cw wc).length + nT ks) ca.length))).2 (nF ks + (cwAll count cw wc).length) (nF ks + (cwAll count cw wc).length + (nT ks + ca.length))).bodies.length + (j + 1)) by omega]
        exact this)
      (by rw [Nat.add_assoc, Nat.add_assoc nb, Nat.add_comm 1]; exact hN)
    rw [failsA_ask_done _ _ _ hT (nth_ev_app _ _ _ _ _ _ hc3.1)
      (fun x hx => nth_ev_app _ _ _ _ _ x ((List.mem_append.1 hx).elim (hi3.2.2.1 x) (hw.2.2.1 x)))
      (fun x hx => anth_ev_app _ _ _ _ _ x ((List.mem_append.1 hx).elim (hi3.2.2.2.1 x) (hra2 x)))]
    refine ⟨c', a', fun hG α K => Eq.trans ?_ (g1 ((((hG.ev _ _).ev _ _).ev _ _).app _) α K), g2⟩
    show Except.bind (loopExc (fun (t : Nat) (s : StK ks) => body.run μ cd F (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) ctx r), aputs .nil (ks.length + (cwAll count cw wc).length) (List.map (aval ac) ca))).1 (bindL ks 0 (wordsOf ks s) (arrsOf ks s) (puts .nil ks.length (denOuts μ cd (cwAll count cw wc) ctx r), aputs .nil (ks.length + (cwAll count cw wc).length) (List.map (aval ac) ca))).2 (min t (count.den μ cd ctx r)) (ForInStep (StK ks)) (fun vals c1 a1 => endA μ cd ks vals c1 a1 (min t (count.den μ cd ctx r)))) (count.den μ cd ctx r) (packV μ cd ks init ctx ac r)) _ = _
    rw [hloop]; rfl

/-- The nodes of every body compute it. -/
theorem ap_sound : ∀ (p : Ap), Sound μ cd Bs F fm p
  | .ret vals => sound_ret vals
  | .word d o rest => sound_word d o rest (ap_sound rest)
  | .arr d o rest => sound_arr d o rest (ap_sound rest)
  | .req orElse t data args rest => sound_req orElse t data args rest (ap_sound rest)
  | .join t a b ks at_ rest => sound_join t a b ks at_ rest (ap_sound a) (ap_sound b) (ap_sound rest)
  | .loop count ks init cw wc ca body at_ rest =>
    sound_loop count ks init cw wc ca body at_ rest (ap_sound body) (ap_sound rest)
  | .call g args ks at_ rest => sound_call g args ks at_ rest (ap_sound rest)

end

/-! ### The functions, and the whole kernel -/

theorem fnAt_snoc : ∀ (fm : FnTable) (x : Nat × List Bool × List Bool × List Bool) (g : Nat) (y : Nat × List Bool × List Bool × List Bool),
    fnAt (fm ++ [x]) g = some y → (fnAt fm g = some y ∧ g < fm.length) ∨ (g = fm.length ∧ y = x)
  | [], _, 0, _, h => .inr ⟨rfl, (Option.some.inj h).symm⟩
  | [], _, _ + 1, _, h => by cases h
  | _ :: fm, _, 0, _, h => .inl ⟨h, Nat.succ_pos _⟩
  | _ :: fm, x, g + 1, y, h =>
    (fnAt_snoc fm x g y h).elim (fun h' => .inl ⟨h'.1, Nat.succ_lt_succ h'.2⟩)
      (fun h' => .inr ⟨congrArg (· + 1) h'.1, h'.2⟩)

theorem fns_flag : ∀ (l : List (List Bool × Ap)) (fm : FnTable) (Bs : List Kernel.Body) (ok : Bool),
    (fnsComp l fm Bs ok).2.2 = true → ok = true
  | [], _, _, _, h => h
  | (pk, body) :: l, fm, Bs, ok, h => by
      simp only [fnsComp] at h
      have := fns_flag l _ _ _ h
      simp only [Bool.and_eq_true] at this
      exact this.1.1

theorem fns_prefix : ∀ (l : List (List Bool × Ap)) (fm : FnTable) (Bs : List Kernel.Body) (ok : Bool) (j : Nat)
    (Bd : Kernel.Body), Kernel.bodyAt Bs j = some Bd → Kernel.bodyAt (fnsComp l fm Bs ok).2.1 j = some Bd
  | [], _, _, _, _, _, h => h
  | (pk, body) :: l, fm, Bs, ok, j, Bd, h => by
      simp only [fnsComp]
      exact fns_prefix l _ _ _ j Bd (bodyAt_left _ _ j Bd h)

/-- Each function is a body of the kernel that, applied, gives what the
    function does. -/
theorem fns_known {μ : Nat} {cd : Call} (All : List Kernel.Body) : ∀ (l : List (List Bool × Ap)) (fm : FnTable)
    (Bs : List Kernel.Body) (ok : Bool) (F : AFns), (fnsComp l fm Bs ok).2.2 = true →
    (∀ j Bd, Kernel.bodyAt (fnsComp l fm Bs ok).2.1 j = some Bd → Kernel.bodyAt All j = some Bd) →
    KnownAt μ cd All F fm Bs.length →
    KnownAt μ cd All (afnsOf μ cd l fm.length F) (fnsComp l fm Bs ok).1 (fnsComp l fm Bs ok).2.1.length
  | [], _, _, _, _, _, _, hK => hK
  | (pk, body) :: l, fm, Bs, ok, F, hok, hpre, hK => by
      simp only [fnsComp] at hok hpre
      have hflag := fns_flag l _ _ _ hok
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hflag
      have hpre' : ∀ j Bd, Kernel.bodyAt (Bs ++ ((body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies ++ [(⟨prelude (nF pk) (nT pk) ++ (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).nodes, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).ws, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).as, [], none⟩ : Kernel.Body)])) j = some Bd → Kernel.bodyAt All j = some Bd :=
        fun j Bd h => hpre j Bd (fns_prefix l _ _ _ j Bd h)
      have hK' : KnownAt μ cd All ((fun (j : Nat) (ks : List Bool) (ws : List Nat) (as : List (Array Nat)) => cond (Nat.beq j fm.length) (body.run μ cd F (bindL pk 0 ws as (.nil, .nil)).1 (bindL pk 0 ws as (.nil, .nil)).2 0 (StK ks) (fun vals c ac => .ok (packV μ cd ks vals c ac 0))) (F j ks ws as)) : AFns) (fm ++ [(Bs.length + (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies.length, pk, kinds body.rets, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).fit)]) (Bs ++ ((body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies ++ [(⟨prelude (nF pk) (nT pk) ++ (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).nodes, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).ws, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).as, [], none⟩ : Kernel.Body)])).length := by
        intro g b0 pk0 rk0 mask hg
        cases fnAt_snoc fm _ g _ hg with
        | inl h =>
          obtain ⟨h1, h2⟩ := hK g b0 pk0 rk0 mask h.1
          refine ⟨by rw [List.length_append]; omega, fun N hN ws as hw ha hs => ?_⟩
          obtain ⟨s, e1, e2, e3⟩ := h2 N hN ws as hw ha hs
          have hne : Nat.beq g fm.length = false := by
            cases hq : Nat.beq g fm.length with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true hq) (Nat.ne_of_lt h.2)
          refine ⟨s, ?_, e2, e3⟩
          show cond (Nat.beq g fm.length) _ (F g rk0 ws as) = _
          rw [hne]; exact e1
        | inr h =>
          obtain ⟨hgi, hx⟩ := h
          cases hx
          subst hgi
          refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun N hN ws as hw ha hs => ?_⟩
          have hbd : Kernel.bodyAt All (Bs.length + (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies.length) = some (⟨prelude (nF pk) (nT pk) ++ (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).nodes, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).ws, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).as, [], none⟩ : Kernel.Body) :=
            hpre' _ _ ((bodyAt_right Bs _ _).trans (bodyAt_right (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies [(⟨prelude (nF pk) (nT pk) ++ (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).nodes, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).ws, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).as, [], none⟩ : Kernel.Body)] 0))
          obtain ⟨c', a', xs, hxs, h1, houts, _, _⟩ := frame_ok (μ := μ) (cd := cd) (Bs := All) (F := F) (fm := fm) body
            (ap_sound body) pk 0 0 none false .nil Bs.length (Bs.length + (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies.length)
            (Kernel.callEnv ⟨ws, as.map Array.toList⟩) 0 ws as [] [] hw ha rfl rfl hs
            (fun _ h => absurd h List.not_mem_nil) (fun j _ => by rw [List.append_nil]; rfl)
            (Kernel.nth_past ws (nF pk) (by omega)) (fun j => by rw [List.map_nil, List.append_nil]; rfl)
            hflag.1.2 hK (fun j Bd h => hpre' _ Bd (by rw [bodyAt_right]; exact bodyAt_left _ _ j Bd h))
            (Nat.le_refl _) (Inv.nil _ _) (fun x hx => by cases hx)
          -- a function asks nothing
          have hxs : xs = none := hxs.trans (congrArg (failsA _ _ _) hflag.2)
          subst hxs
          obtain ⟨fit, houts⟩ := houts rfl
          have hp := packV_parts (μ := μ) (cd := cd) c' a' 0 body.rets
          refine ⟨packV μ cd (kinds body.rets) body.rets c' a' 0, ?_, by rw [hp.1]; exact fit, ?_,
            fun x hx => houts.2.2.2.2 x (by rw [hp.2] at hx; exact hx)⟩
          · show cond (Nat.beq fm.length fm.length) _ _ = _
            rw [Nat.beq_refl]; exact h1 _ _
          · rw [called_at μ cd hbd N hN, hp.1, hp.2, ← houts.1, ← houts.2.1]; rfl
      have ih := fns_known All l (fm ++ [(Bs.length + (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies.length, pk, kinds body.rets, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).fit)]) (Bs ++ ((body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).bodies ++ [(⟨prelude (nF pk) (nT pk) ++ (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).nodes, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).ws, (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).as, [], none⟩ : Kernel.Body)])) (ok && (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).ok && (body.comp fm [] false none .nil pk.length Bs.length (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).1 (bindI pk 0 (List.range' 0 (nF pk)) (List.range' (nF pk) (nT pk)) ((.nil, .nil) : Trie Nat × Trie Nat)).2 (nF pk) (nF pk + nT pk)).reqs.isEmpty) ((fun (j : Nat) (ks : List Bool) (ws : List Nat) (as : List (Array Nat)) => cond (Nat.beq j fm.length) (body.run μ cd F (bindL pk 0 ws as (.nil, .nil)).1 (bindL pk 0 ws as (.nil, .nil)).2 0 (StK ks) (fun vals c ac => .ok (packV μ cd ks vals c ac 0))) (F j ks ws as)) : AFns) hok hpre hK'
      rw [List.length_append, List.length_singleton] at ih
      exact ih

theorem outcome_fails (μ : Nat) (cd : Call) (L : Kernel.Loops) (env : Kernel.Env) (g : List Kernel.Node)
    (outs : List Nat) (reqs : List AReq) (hr : ransOk g reqs = true) :
    (∀ d, failsA L (Kernel.eval μ cd L env g).1 (Kernel.eval μ cd L env g).2 reqs = some d →
      Kernel.outcomeOf μ cd L env g outs (reqs.map AReq.req) = .reverts d) ∧
    (failsA L (Kernel.eval μ cd L env g).1 (Kernel.eval μ cd L env g).2 reqs = none →
      Kernel.outcomeOf μ cd L env g outs (reqs.map AReq.req) =
        .returns (outs.map (nth (Kernel.eval μ cd L env g).1))) := by
  constructor
  · intro d h; simp only [Kernel.outcomeOf, firstFailure_rans L g _ _ reqs hr, h]
  · intro h; simp only [Kernel.outcomeOf, firstFailure_rans L g _ _ reqs hr, h]

/-- A body the compiler did not refuse, with its functions: its kernel
    does what the body does. -/
theorem arr_plain (μ : Nat) (cd : Call) (fns : List (List Bool × Ap)) (p : Ap) (h : Ap.checked fns p = true) :
    (Ap.kernel μ fns p).outcome cd =
      Outcome.of (p.run μ cd (afnsOf μ cd fns 0 noAFns) .nil .nil 0 (List Nat)
        fun vals c _ => .ok (wds μ cd vals c 0)) := by
  unfold Ap.checked at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨hfns, hok⟩, has⟩, hrans⟩ := h
  have hK := fns_known (μ := μ) (cd := cd) ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies) fns [] [] true noAFns hfns
    (fun j Bd hj => bodyAt_left _ _ j Bd hj) (fun g b pk rk mask hg => by cases hg)
  obtain ⟨c', a', h1, h2⟩ := ap_sound (μ := μ) (cd := cd) (Bs := ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies)) (F := afnsOf μ cd fns 0 noAFns)
    (fm := (fnsComp fns [] [] true).1) p [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies).length Kernel.noEnv 0 [] [] .nil .nil
    hok hK (fun j Bd hj => by rw [bodyAt_right]; exact hj) (by rw [List.length_append]; exact Nat.le_refl _)
    rfl rfl (Tied.nil _) (fun k i hk => by simp [Trie.get] at hk) (Inv.nil _ _) (fun x hx => by cases hx)
  have h1 := h1 (GdOn.nil _) (List Nat) fun vals c _ => .ok (wds μ cd vals c 0)
  have hof := outcome_fails μ cd (Kernel.loopsOf μ cd ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies)) Kernel.noEnv (p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ([] : List Nat).length).nodes (p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ([] : List Nat).length).ws (p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ([] : List Nat).length).reqs hrans
  cases hfl : failsA (Kernel.loopsBelow μ cd ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies) ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies).length) (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies) ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies).length) Kernel.noEnv (p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ([] : List Nat).length).nodes [] []).1 (Kernel.evalFrom μ cd (Kernel.loopsBelow μ cd ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies) ((fnsComp fns [] [] true).2.1 ++ (p.flat fns).bodies).length) Kernel.noEnv (p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ([] : List Nat).length).nodes [] []).2 (p.comp (fnsComp fns [] [] true).1 [] true none .nil 0 (fnsComp fns [] [] true).2.1.length .nil .nil 0 ([] : List Nat).length).reqs with
  | some d =>
    rw [hfl] at h1
    exact (hof.1 d hfl).trans (by rw [h1]; rfl)
  | none =>
    rw [hfl] at h1
    exact (hof.2 hfl).trans (by rw [h1]; exact congrArg Outcome.returns (h2 (Or.inr hfl)).2.1)

/-- info: 'Adder.arr_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms arr_plain

end Adder
