/-
Check the optimizer's first graph against the source, before either
lowering. Each mapped position agrees on the word, the array and any
failure. A body relying on its counter bound may only be entered as a
loop with a checked word count. No invariant on array entries is assumed.
-/
import Adder.Simplify
import Adder.Region

namespace Adder.Kernel.Simplify

structure Cert where
  src : Ctx
  dst : Ctx
  map : Trie Nat

def Cert.atN (t : Cert) := mw t.map

/-- A clamped trip count can be used for the counter proof in an inner
    loop. For a minimum, either operand bounds the result. -/
def countWord (c : Ctx) (x : Nat) : Bool :=
  small c none x || match get c x with
  | some (.ite t a b) =>
    (small c none a && small c none b) ||
    (decide (get c t = some (.op .lt [a,b])) && (small c none a || small c none b))
  | _ => false

def allowed (c : Ctx) (ls : List Nat) : Node → Bool
  | .loop b x .. => !(ls.contains b) || countWord c x
  | .call b .. => !(ls.contains b)
  | _ => true

def scalar : Node → Bool
  | .op .. | .num .. | .wvar .. | .word .. | .read .. | .aget .. => true
  | _ => false

/-- Follow a bounded chain of functional updates to a fresh array.
    Even a matching store only forwards if the index was in range. -/
def slot (c : Ctx) (k : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f+1, a =>
    match get c a with
    | some (.anew n v) =>
      match lit c n with
      | some len => if k < len then some v else none
      | none => none
    | some (.aset b i v) =>
      match slot c k f b, lit c i with
      | some x, some j => some (if k = j then v else x)
      | _, _ => none
    | _ => none

theorem slot_ok {μ : Nat} {cd : Call} {L : Loops} {env : Env} {ir : List Node} {c : Ctx}
    (hc : CtxOk ir c) (k : Nat) :
    ∀ f a w, slot c k f a = some w →
      k < (aden μ cd L env ir a).length ∧
      nth (aden μ cd L env ir a) k = den μ cd L env ir w
  | 0, _, _, e => by cases e
  | f+1, a, w, e => by
    simp only [slot] at e
    split at e
    · rename_i n v h
      have lt := readsB_sound _ (lookup h).2
      rw [aden_anew _ _ _ _ _ (ctx_node hc (lookup h).1) lt.1 lt.2, List.length_replicate]
      split at e
      · rename_i len hl
        unfold lit at hl
        split at hl
        · cases hl
          rw [den_num _ _ _ _ _ (ctx_node hc (by assumption))]
          split at e
          · cases e
            exact ⟨by assumption, nth_replicate _ _ _ (by assumption)⟩
          · cases e
        · cases hl
      · cases e
    · rename_i b i v h
      have lt := readsB_sound _ (lookup h).2
      rw [aden_aset _ _ _ _ _ (ctx_node hc (lookup h).1) lt.1 lt.2.1 lt.2.2, setAt_length]
      split at e
      · rename_i x j hx hj
        have ih := slot_ok (μ := μ) (cd := cd) (L := L) (env := env) hc k f b x hx
        cases e
        unfold lit at hj
        split at hj
        · cases hj
          rw [den_num _ _ _ _ _ (ctx_node hc (by assumption))]
          refine ⟨ih.1, ?_⟩
          split
          · subst k; exact nth_setAt_same _ _ _ ih.1
          · rw [nth_setAt_other _ _ _ _ (by assumption), ih.2]
        · cases hj
      · cases e
    · cases e

/-- Copies constructed by replaying a sparse initializer. The allocation
    length and every index and value must agree, even for no-op writes. -/
def replay (c : Ctx) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, a, b =>
    match get c a, get c b with
    | some (.anew n z), some (.anew m w) => decide (n = m ∧ z = w)
    | some (.aset x i v), some (.aset y j w) => decide (i = j ∧ v = w) && replay c f x y
    | _, some (.aite p x _) => decide (a = x) && isNum c p 1
    | _, _ => false

theorem replay_ok {μ : Nat} {cd : Call} {L : Loops} {env : Env} {ir : List Node} {c : Ctx}
    (hc : CtxOk ir c) : ∀ f a b, replay c f a b = true →
      aden μ cd L env ir a = aden μ cd L env ir b
  | 0, _, _, h => by cases h
  | f+1, a, b, h => by
    simp only [replay] at h
    split at h
    · rename_i n z m w ha hb
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true h
      rw [aden_eq _ _ _ _ _ _ _ (ctx_node hc (lookup ha).1) (readsB_sound _ (lookup ha).2),
          aden_eq _ _ _ _ _ _ _ (ctx_node hc (lookup hb).1) (readsB_sound _ (lookup hb).2)]
    · rename_i x i v y j w ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl,rfl⟩,h⟩ := h
      have l := readsB_sound _ (lookup ha).2
      have r := readsB_sound _ (lookup hb).2
      rw [aden_aset _ _ _ _ _ (ctx_node hc (lookup ha).1) l.1 l.2.1 l.2.2,
          aden_aset _ _ _ _ _ (ctx_node hc (lookup hb).1) r.1 r.2.1 r.2.2,
          replay_ok hc f x y h]
    · rename_i p x y _ hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have e := readsB_sound _ (lookup hb).2
      rw [aden_aite _ _ _ _ _ (ctx_node hc (lookup hb).1) e.1 e.2.1 e.2.2,
          isNum_sound hc h.2, h.1, if_neg (by decide)]
    · cases h

/-- A destructive call may receive copies of just the shared arguments. -/
def replayArgs (c : Ctx) : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b || replay c 33 a b) && replayArgs c as bs
  | _, _ => false

theorem replayArgs_ok {μ : Nat} {cd : Call} {L : Loops} {env : Env} {ir : List Node} {c : Ctx}
    (hc : CtxOk ir c) : ∀ as bs, replayArgs c as bs = true →
      as.map (aden μ cd L env ir) = bs.map (aden μ cd L env ir)
  | [], [], _ => rfl
  | a::as, b::bs, h => by
    simp only [replayArgs,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rw [List.map_cons,List.map_cons,replayArgs_ok hc as bs h.2]
    rcases h.1 with rfl | e
    · rfl
    · rw [replay_ok hc 33 a b e]
  | [], _::_, h | _::_, [], h => by cases h

/-- Detect an empty-array test after arbitrary length-preserving stores. -/
def emptyTest (c : Ctx) (t : Nat) : Option Bool :=
  match get c t with
  | some (.op .iszero [j]) => match get c j with
    | some (.alen a) => match get c (aroot c (a+1) a) with
      | some (.anew n _) => match get c n with
        | some (.num k) => some (decide (k % W = 0))
        | _ => none
      | _ => none
    | _ => none
  | _ => none

theorem emptyTest_ok {μ : Nat} {cd : Call} {L : Loops} {env : Env} {ir : List Node} {c : Ctx}
    {t : Nat} {b : Bool} (hc : CtxOk ir c) (h : emptyTest c t = some b) :
    den μ cd L env ir t = if b then 1 else 0 := by
  unfold emptyTest at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ j ht _ a hj _ n v ha _ k hn
  have hl := readsB_sound _ (lookup ha).2
  rw [den_op μ cd L env ir (ctx_node hc (lookup ht).1) (readsB_sound _ (lookup ht).2)]
  simp only [List.map, Op.eval, den_alen μ cd L env ir (ctx_node hc (lookup hj).1)
    (readsB_sound _ (lookup hj).2)]
  rw [← aroot_len hc (a+1) a, aden_anew μ cd L env ir (ctx_node hc (lookup ha).1) hl.1 hl.2,
    List.length_replicate, den_num μ cd L env ir (ctx_node hc (lookup hn).1)]
  cases h
  simp

/-- A read or length can select the result of the same observation
    on the two arrays. Neither a common base nor equal lengths is needed. -/
def version (c : Ctx) : Node → Node → Bool
  | .loop i n ws as o, .loop j m vs bs q =>
    decide (i = j ∧ n = m ∧ ws = vs ∧ o = q) && replayArgs c as bs
  | .call i ws as o, .call j vs bs q =>
    decide (i = j ∧ ws = vs ∧ o = q) && replayArgs c as bs
  | .aite p x y, .aite q l r => match emptyTest c p with
    | some b => decide (p = q ∧ l = (if b then x else y) ∧ r = l)
    | none => false
  | .aset a i v, .aset b j w => decide (i = j ∧ v = w) && replay c 33 a b
  | .aite p x y, .aset a i v =>
    match get c x, get c y, get c v with
    | some (.aset b j l), some (.aset d k r), some (.ite t u w) =>
      decide (j = i ∧ k = i ∧ p = t ∧ l = u ∧ r = w) &&
        (decide (a = b) || replay c 33 a b) && (decide (a = d) || replay c 33 a d)
    | _,_,_ => false
  | .aget a i, .ite t l r =>
    match get c a with
    | some (.aite p x y) => decide (p = t ∧ get c l = some (.aget x i) ∧ get c r = some (.aget y i))
    | _ => false
  | .alen a, .ite t l r =>
    match get c a with
    | some (.aite p x y) => decide (p = t ∧ get c l = some (.alen x) ∧ get c r = some (.alen y))
    | _ => false
  | _, _ => false

def matchesNode (c : Ctx) (r : Option Nat) (w : Nat) (n n' : Node) : Bool :=
  decide (n = n') || version c n n' || match n with
  | .op o xs => scalar n' && step c r w o xs
  | .aget a i =>
    match c.node a, c.node i with
    | some (.alit []), _ => decide (n' = .num 0)
    | some (.alit xs), some (.num k) => decide (n' = .num (nth xs k))
    | _, some (.num k) => scalar n' && decide (slot c k 9 a = some w)
    | _, _ => false
  | .alen a =>
    match c.node a with
    | some (.alit xs) => decide (n' = .num (xs.length % W))
    | _ => false
  | _ => false

def check (t : Cert) (ls : List Nat) (r : Option Nat) (i : Nat) : Bool :=
  match get t.src i, get t.dst (t.atN i) with
  | some n, some n' =>
    let u := n.sent t.atN t.atN
    allowed t.dst ls u && matchesNode t.dst r (t.atN i) u n'
  | _, _ => false

def checks (t : Cert) (ls : List Nat) (r : Option Nat) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => check t ls r (lo+n) && checks t ls r lo n

def Passed (t : Cert) (ls : List Nat) (r : Option Nat) (lo hi : Nat) :=
  ∀ i, lo ≤ i → i < hi → check t ls r i = true

variable {t : Cert} {ls : List Nat} {r : Option Nat} {lo mid hi : Nat}
theorem passed : ∀ {n}, checks t ls r lo n = true → Passed t ls r lo (lo+n)
  | 0, _ => by intro i h h'; omega
  | n+1, h => by
    simp only [checks, Bool.and_eq_true] at h
    intro i a b
    by_cases e : i = lo+n
    · exact e.symm ▸ h.1
    · exact passed h.2 i a (by omega)

theorem Passed.join (a : Passed t ls r lo mid) (b : Passed t ls r mid hi) : Passed t ls r lo hi :=
  fun i h k => if e : i < mid then a i h e else b i (by omega) k

structure Rel (ls : List Nat) (L L' : Loops) : Prop where
  loop : ∀ b n σ, (ls.contains b = true → n < W) → L'.turned b n σ = L.turned b n σ
  call : ∀ b σ, ls.contains b = false → L'.called b σ = L.called b σ

variable {L L' : Loops} {μ : Nat} {cd : Call} {env : Env} {g ir : List Node}

def Bound (r : Option Nat) (env : Env) := ∀ j, r = some j → env j < W

theorem values (hi : CtxOk ir t.dst) (hb : Bound r env) :
    Values t.dst r (den μ cd L' env ir) where
  num e := den_num _ _ _ _ _ (ctx_node hi e)
  op e := den_op _ _ _ _ _ (ctx_node hi (lookup e).1) (readsB_sound _ (lookup e).2)
  word e := isWordNode_sound hi e
  counter e h := by rw [den_wvar _ _ _ _ _ (ctx_node hi e)]; exact hb _ h

theorem countWord_ok (hi : CtxOk ir t.dst) {x : Nat} (h : countWord t.dst x = true) :
    den μ cd L env ir x < W := by
  have hs : Values t.dst none (den μ cd L env ir) :=
    values hi (fun _ e => nomatch e)
  simp only [countWord, Bool.or_eq_true] at h
  rcases h with h | h
  · exact small_ok hs h
  split at h
  · rename_i c a b e
    have lt := readsB_sound _ (lookup e).2
    rw [den_ite μ cd L env ir (ctx_node hi (lookup e).1) lt.1 lt.2.1 lt.2.2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with both | ⟨test, either⟩
    · split <;> first | exact small_ok hs both.1 | exact small_ok hs both.2
    rw [hs.op test]
    simp only [List.map_cons, List.map_nil, Op.eval]
    rcases either with h | h <;> have := small_ok hs h <;> (by_cases he : den μ cd L env ir a < den μ cd L env ir b <;> simp [he] <;> omega)
  · contradiction

def result (μ : Nat) (cd : Call) (L : Loops) (env : Env) (v : List Nat) (a : List (List Nat)) (n : Node) :=
  (evalNode μ cd L env v a n, failureAt L v a n)

theorem related (hl : Rel ls L L') (hi : CtxOk ir t.dst) (n : Node) (e : allowed t.dst ls n = true) :
    result μ cd L' env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 n =
    result μ cd L env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 n := by
  cases n with
  | loop b x init ainit out =>
    have h : ls.contains b = true → den μ cd L' env ir x < W := by
      intro h
      exact countWord_ok hi (by simpa only [allowed,h,Bool.not_true,Bool.false_or] using e)
    unfold den at h
    simp only [result, evalNode, failureAt, hl.loop b _ _ h]
  | call b args aargs out =>
    have h : ls.contains b = false := by simpa [allowed] using e
    simp only [result, evalNode, failureAt, hl.call b _ h]
  | _ => rfl

def atNode (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (i : Nat) :=
  ((den μ cd L env g i, aden μ cd L env g i),
   (nodeAt g i).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2))

theorem expose {c : Ctx} {i n} (hc : CtxOk g c) (h : get c i = some n) :
    atNode μ cd L env g i = result μ cd L env (eval μ cd L env g).1 (eval μ cd L env g).2 n := by
  have hn := ctx_node hc (lookup h).1
  have hr := readsB_sound _ (lookup h).2
  rw [atNode, den_eq _ _ _ _ _ _ _ hn hr, aden_eq _ _ _ _ _ _ _ hn hr, hn]
  rfl

theorem version_ok (hi : CtxOk ir t.dst) {n n' : Node} (h : version t.dst n n' = true) :
    result μ cd L' env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 n' =
      result μ cd L' env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 n := by
  unfold version at h
  split at h
  · rename_i i n ws as o j m vs bs q
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,rfl,rfl,rfl⟩,e⟩ := h
    have eq := replayArgs_ok (μ := μ) (cd := cd) (L := L') (env := env) hi as bs e
    unfold aden at eq
    simp only [result,evalNode,stOf,failureAt,eq]
  · rename_i i ws as o j vs bs q
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,rfl,rfl⟩,e⟩ := h
    have eq := replayArgs_ok (μ := μ) (cd := cd) (L := L') (env := env) hi as bs e
    unfold aden at eq
    simp only [result,evalNode,stOf,failureAt,eq]
  · rename_i p x y q l r
    split at h
    · rename_i b hb
      obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true h
      have e := emptyTest_ok (μ := μ) (cd := cd) (L := L') (env := env) hi hb
      unfold den at e
      cases b <;> simp [result, evalNode, failureAt, e]
    · cases h
  · rename_i a i v b j w
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl,rfl⟩,h⟩ := h
    have e := replay_ok (μ := μ) (cd := cd) (L := L') (env := env) hi 33 a b h
    unfold aden at e
    simp only [result, evalNode, failureAt, e]
  · rename_i p x y a i v
    split at h
    · rename_i b j l d k r test u w hx hy hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl,rfl,rfl,rfl,rfl⟩,eb⟩,ed⟩ := h
      have same : ∀ z, a = z ∨ replay t.dst 33 a z = true →
          aden μ cd L' env ir a = aden μ cd L' env ir z := by
        intro z hz
        rcases hz with rfl | e
        · rfl
        · exact replay_ok hi 33 a z e
      have fx := readsB_sound _ (lookup hx).2
      have fy := readsB_sound _ (lookup hy).2
      have fv := readsB_sound _ (lookup hv).2
      let val := den μ cd L' env ir
      let arr := aden μ cd L' env ir
      change ((0,setAt (arr a) (val k) (val v)), none) =
        ((0,if val p = 0 then arr y else arr x), none)
      unfold val arr
      rw [den_ite _ _ _ _ _ (ctx_node hi (lookup hv).1) fv.1 fv.2.1 fv.2.2,
          aden_aset _ _ _ _ _ (ctx_node hi (lookup hx).1) fx.1 fx.2.1 fx.2.2,
          aden_aset _ _ _ _ _ (ctx_node hi (lookup hy).1) fy.1 fy.2.1 fy.2.2,
          ← same b eb, ← same d ed]
      split <;> rfl
    · cases h
  · rename_i a i t' l r
    split at h
    · rename_i p x y ha
      obtain ⟨rfl,hl,hr⟩ := of_decide_eq_true h
      have u := readsB_sound _ (lookup ha).2
      have v := readsB_sound _ (lookup hl).2
      have z := readsB_sound _ (lookup hr).2
      let d := den μ cd L' env ir
      change ((if d p = 0 then d r else d l, []), none) =
        ((nth (aden μ cd L' env ir a) (d i), []), none)
      unfold d
      rw [aden_aite _ _ _ _ _ (ctx_node hi (lookup ha).1) u.1 u.2.1 u.2.2,
          den_aget _ _ _ _ _ (ctx_node hi (lookup hl).1) v.1 v.2,
          den_aget _ _ _ _ _ (ctx_node hi (lookup hr).1) z.1 z.2]
      split <;> rfl
    · cases h
  · rename_i a t' l r
    split at h
    · rename_i p x y ha
      obtain ⟨rfl,hl,hr⟩ := of_decide_eq_true h
      have u := readsB_sound _ (lookup ha).2
      let d := den μ cd L' env ir
      change ((if d p = 0 then d r else d l, []), none) =
        (((aden μ cd L' env ir a).length % W, []), none)
      unfold d
      rw [aden_aite _ _ _ _ _ (ctx_node hi (lookup ha).1) u.1 u.2.1 u.2.2,
          den_alen _ _ _ _ _ (ctx_node hi (lookup hl).1) (readsB_sound _ (lookup hl).2),
          den_alen _ _ _ _ _ (ctx_node hi (lookup hr).1) (readsB_sound _ (lookup hr).2)]
      split <;> rfl
    · cases h
  · cases h

theorem match_ok (hi : CtxOk ir t.dst) (hb : Bound r env) {w n n'}
    (hd : get t.dst w = some n') (e : matchesNode t.dst r w n n' = true) :
    atNode μ cd L' env ir w = result μ cd L' env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 n := by
  simp only [matchesNode, Bool.or_eq_true, decide_eq_true_eq] at e
  rcases e with (rfl | hv) | e
  · exact expose hi hd
  · exact (expose hi hd).trans (version_ok hi hv)
  split at e
  · rename_i o xs
    simp only [Bool.and_eq_true] at e
    have hv := step_ok (values (μ := μ) (cd := cd) (L' := L') hi hb) e.2
    have eq := expose (μ := μ) (cd := cd) (L := L') (env := env) hi hd
    have h := e.1
    have tail : (atNode μ cd L' env ir w).1.2 = [] ∧ (atNode μ cd L' env ir w).2 = none := by
      rw [eq]
      cases n' <;> first | exact ⟨rfl,rfl⟩ | cases h
    exact Prod.ext (Prod.ext hv tail.1) tail.2
  · rename_i a i
    split at e
    · have he := of_decide_eq_true e
      subst n'
      rw [expose hi hd]
      change ((0, []), none) = ((nth (aden μ cd L' env ir a) (den μ cd L' env ir i), []), none)
      rw [aden_alit _ _ _ _ _ (xs := []) (ctx_node hi (by assumption))]
      rfl
    · rename_i xs k _ ha hk
      have he := of_decide_eq_true e
      subst n'
      rw [expose hi hd]
      change ((nth xs k, []), none) = ((nth (aden μ cd L' env ir a) (den μ cd L' env ir i), []), none)
      rw [aden_alit _ _ _ _ _ (ctx_node hi ha), den_num _ _ _ _ _ (ctx_node hi hk)]
    · rename_i k hk _ _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      have hv := (slot_ok (μ := μ) (cd := cd) (L := L') (env := env) hi k 9 a w e.2).2
      have tail : (atNode μ cd L' env ir w).1.2 = [] ∧ (atNode μ cd L' env ir w).2 = none := by
        rw [expose hi hd]
        have h := e.1
        cases n' <;> first | exact ⟨rfl,rfl⟩ | cases h
      refine Prod.ext (Prod.ext ?_ tail.1) tail.2
      change den μ cd L' env ir w = nth (aden μ cd L' env ir a) (den μ cd L' env ir i)
      rw [den_num _ _ _ _ _ (ctx_node hi hk), hv]
    · cases e
  · rename_i a
    split at e
    · rename_i xs ha
      have he := of_decide_eq_true e
      subst n'
      rw [expose hi hd]
      change ((xs.length % W, []), none) = (((aden μ cd L' env ir a).length % W, []), none)
      rw [aden_alit _ _ _ _ _ (ctx_node hi ha)]
    · cases e
  · cases e

def Agree (μ : Nat) (cd : Call) (L L' : Loops) (env : Env) (g ir : List Node) (t : Cert) (n : Nat) :=
  ∀ i, i < n → atNode μ cd L' env ir (t.atN i) = atNode μ cd L env g i

theorem agree (hl : Rel ls L L') (hg : CtxOk g t.src) (hi : CtxOk ir t.dst) (hb : Bound r env)
    (ok : Passed t ls r 0 lo) : Agree μ cd L L' env g ir t lo := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro lt
    have e := ok i (Nat.zero_le _) lt
    unfold check at e
    split at e
    · rename_i n n' hn hd
      simp only [Bool.and_eq_true] at e
      rw [match_ok hi hb hd e.2, related hl hi _ e.1, expose hg hn]
      have hr := (lookup hn).2
      simp only [Node.readsB, Bool.and_eq_true] at hr
      have hw : ∀ j, j ∈ n.wrefs → den μ cd L' env ir (t.atN j) = den μ cd L env g j := by
        intro j hj
        have l := allBelowB_mem _ hr.1 j hj
        exact congrArg (fun u => u.1.1) (ih j l (by omega))
      have ha : ∀ j, j ∈ n.arefs → aden μ cd L' env ir (t.atN j) = aden μ cd L env g j := by
        intro j hj
        have l := allBelowB_mem _ hr.2 j hj
        exact congrArg (fun u => u.1.2) (ih j l (by omega))
      exact Prod.ext (evalNode_sent μ cd L env n hw ha) (failureAt_sent L n hw ha)
    · cases e

def asks (f : Nat → Nat) (n : Nat) : List Req → List Req → Bool
  | [], [] => true
  | .nonzero i a [] :: rs, .nonzero j b [] :: ss =>
    decide (i < n ∧ j = f i ∧ a = b) && asks f n rs ss
  | .ran i :: rs, .ran j :: ss => decide (i < n ∧ j = f i) && asks f n rs ss
  | .ranIf x i :: rs, .ranIf y j :: ss =>
    decide (i < n ∧ j = f i ∧ x < n ∧ y = f x) && asks f n rs ss
  | _, _ => false

variable {n : Nat}

theorem Agree.word (h : Agree μ cd L L' env g ir t n) {i} (e : i < n) :
    nth (eval μ cd L' env ir).1 (t.atN i) = nth (eval μ cd L env g).1 i :=
  congrArg (fun u => u.1.1) (h i e)

theorem Agree.failed (h : Agree μ cd L L' env g ir t n) {i} (e : i < n) :
    (nodeAt ir (t.atN i)).bind (failureAt L' (eval μ cd L' env ir).1 (eval μ cd L' env ir).2) =
    (nodeAt g i).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) :=
  congrArg Prod.snd (h i e)

theorem Agree.asksEq (h : Agree μ cd L L' env g ir t n) : ∀ a b, asks t.atN n a b = true →
    firstFailure L' ir (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 b =
    firstFailure L g (eval μ cd L env g).1 (eval μ cd L env g).2 a
  | [], [], _ => rfl
  | .nonzero i a [] :: rs, .nonzero j b [] :: ss, e => by
    simp only [asks, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨l,rfl,rfl⟩,e⟩ := e
    simp only [firstFailure, List.flatMap_nil, h.word l, h.asksEq rs ss e]
  | .ran i :: rs, .ran j :: ss, e => by
    simp only [asks, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨l,rfl⟩,e⟩ := e
    simp only [firstFailure, h.failed l, h.asksEq rs ss e]
  | .ranIf x i :: rs, .ranIf y j :: ss, e => by
    simp only [asks, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨l,rfl,k,rfl⟩,e⟩ := e
    simp only [firstFailure, h.failed l, h.word k, h.asksEq rs ss e]
  | [], _ :: _, e | _ :: _, [], e => by simp [asks] at e
  | .nonzero _ _ (_::_) :: _, _ :: _, e => by simp [asks] at e
  | .nonzero _ _ [] :: _, .nonzero _ _ (_::_) :: _, e => by simp [asks] at e
  | .nonzero .. :: _, .ran .. :: _, e | .nonzero .. :: _, .ranIf .. :: _, e
  | .ran .. :: _, .nonzero .. :: _, e | .ran .. :: _, .ranIf .. :: _, e
  | .ranIf .. :: _, .nonzero .. :: _, e | .ranIf .. :: _, .ran .. :: _, e => by simp [asks] at e

def ends (t : Cert) (n : Nat) (a b : Body) : Bool :=
  decide (b.next = a.next.map t.atN ∧ b.anext = a.anext.map t.atN ∧ b.stop = a.stop.map t.atN) &&
    allBelowB n (a.next ++ a.anext ++ a.stop.toList) && asks t.atN n a.requires b.requires

structure Converts (ls : List Nat) (r : Option Nat) (a b : Body) : Prop where
  valid : ∃ (t : Cert) (n : Nat), CtxOk a.nodes t.src ∧ CtxOk b.nodes t.dst ∧ Passed t ls r 0 n ∧ ends t n a b = true

variable {a b : Body}

def runBody (μ : Nat) (cd : Call) (L : Loops) (env : Env) (a : Body) :=
  let v := eval μ cd L env a.nodes
  (firstFailure L a.nodes v.1 v.2 a.requires, a.next.map (nth v.1),
   a.anext.map (anth v.2), a.stop.map (nth v.1))

theorem Converts.run (e : Converts ls r a b) (hl : Rel ls L L') (hb : Bound r env) :
    runBody μ cd L' env b = runBody μ cd L env a := by
  obtain ⟨t,n,hg,hi,ok,he⟩ := e.valid
  have h := agree (μ := μ) (cd := cd) hl hg hi hb ok
  simp only [ends, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hw,ha,hs⟩,lt⟩,hq⟩ := he
  have below := allBelowB_mem _ lt
  unfold runBody
  simp only [hw, ha, hs, h.asksEq _ _ hq, List.map_map, Option.map_map]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact List.map_congr_left fun i ei => h.word (below i (by simp [ei]))
  · exact List.map_congr_left fun i ei => congrArg (fun u => u.1.2) (h i (below i (by simp [ei])))
  · cases hx : a.stop with
    | none => rfl
    | some i =>
      have hi := h.word (below i (by simp [hx]))
      simp [hi]

def boundAt (ls : List Nat) (i : Nat) (a : Body) : Option Nat :=
  if ls.contains i then some a.next.length else none

theorem Converts.turnEq {i : Nat} (e : Converts ls (boundAt ls i a) a b) (hl : Rel ls L L')
    (k : Nat) (hk : ls.contains i = true → k < W) (σ : St) :
    turn μ cd L' b k σ = turn μ cd L a k σ := by
  have hb : Bound (boundAt ls i a) (loopEnv a.next.length σ k) := by
    intro j hj
    unfold boundAt at hj
    split at hj
    · cases hj; simp [loopEnv, hk (by assumption)]
    · cases hj
  have eq := e.run (μ := μ) (cd := cd) hl hb
  have len : b.next.length = a.next.length := by
    simpa [runBody] using congrArg (fun t => t.2.1.length) eq
  simp only [runBody, Prod.mk.injEq] at eq
  obtain ⟨hf,hw,ha,hs⟩ := eq
  simp only [turn, len, hf, hw, ha]
  cases h₁ : a.stop <;> cases h₂ : b.stop <;> simp only [h₁,h₂,Option.map] at hs
  · rfl
  · cases hs
  · cases hs
  · simp only [Option.some.inj hs]

theorem Converts.turnsEq {i : Nat} (e : Converts ls (boundAt ls i a) a b) (hl : Rel ls L L') :
    ∀ k σ, (ls.contains i = true → k < W) → turns μ cd L' b k σ = turns μ cd L a k σ
  | 0, _, _ => rfl
  | k+1, σ, hk => by
    rw [turns, turns, e.turnEq hl _ hk]
    cases turn μ cd L a (k+1) σ with
    | go s => exact e.turnsEq hl k s fun x => Nat.lt_trans (Nat.lt_succ_self k) (hk x)
    | _ => rfl

theorem Converts.callEq {i : Nat} (e : Converts ls (boundAt ls i a) a b) (hl : Rel ls L L')
    (σ : St) (hi : ls.contains i = false) : applied μ cd L' b σ = applied μ cd L a σ := by
  have hb : Bound (boundAt ls i a) (callEnv σ) := by unfold boundAt; rw [hi]; simp [Bound]
  have eq := e.run (μ := μ) (cd := cd) hl hb
  exact congrArg (fun (p : Option (List Nat) × List Nat × List (List Nat) × Option Nat) =>
    match p.1 with
    | some d => Ended.failed d
    | none => Ended.done ⟨p.2.1,p.2.2.1⟩) eq

variable {bs ds : List Body}

theorem initial (ls : List Nat) (μ : Nat) (cd : Call) (bs ds : List Body) :
    Rel ls (loopsBelow μ cd bs 0) (loopsBelow μ cd ds 0) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Rel.extend (h : Rel ls (loopsBelow μ cd bs n) (loopsBelow μ cd ds n))
    (ha : bodyAt bs n = some a) (hb : bodyAt ds n = some b) (e : Converts ls (boundAt ls n a) a b) :
    Rel ls (loopsBelow μ cd bs (n+1)) (loopsBelow μ cd ds (n+1)) := by
  constructor
  · intro i k σ hk
    simp only [loopsBelow, ha, hb]
    split
    · subst i; exact e.turnsEq h k σ hk
    · exact h.loop _ _ _ hk
  · intro i σ hi
    simp only [loopsBelow, ha, hb]
    split
    · subst i; exact e.callEq h σ hi
    · exact h.call _ _ hi

def top (k : Compiled) : Body := ⟨k.nodes,k.outs,[],k.requires,none⟩

theorem sound {k d : Compiled} (cd : Call) (hm : d.modulus = k.modulus)
    (h : Rel ls (loopsOf k.modulus cd k.bodies) (loopsOf k.modulus cd d.bodies))
    (e : Converts ls none (top k) (top d)) :
    d.outcome cd = k.outcome cd ∧ d.denote cd = k.denote cd := by
  have eq := e.run (cd := cd) (μ := k.modulus) (env := noEnv) h (by simp [Bound])
  simp only [runBody, top, Prod.mk.injEq] at eq
  unfold Compiled.outcome Compiled.denote outcomeOf
  rw [hm]
  simp only [eq.1, eq.2.1]
  exact ⟨trivial, eq.2.1⟩

end Adder.Kernel.Simplify
/-- info: 'Adder.Kernel.Simplify.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.Simplify.sound
