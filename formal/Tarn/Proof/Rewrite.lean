/-
Check the optimizer's first graph against the source, before either
lowering. Each mapped position agrees on the word, the array and any
failure. A body relying on its counter bound may only be entered as a
loop with a checked word count. No invariant on array entries is assumed.
-/
import Tarn.Proof.Simplify
import Tarn.Proof.Region

namespace Tarn.Kernel.Simplify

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
  | .op .. | .num .. | .wvar .. | .word .. | .read .. | .aget .. | .pre ..
  | .hash .. | .hashOf .. | .keccak .. | .ite .. | .alen .. | .value | .size => true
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
          isNum_sound hc h.2, h.1, ite_eq_right (by decide)]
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

/-- Replay a proposed packed lookup for one index. Only the tested index
    may be free in the expression. The outer range check is independent
    of this enumeration, so a wrapping shift offset cannot alias entry 0. -/
def probe (c : Ctx) (x k : Nat) : Nat → Nat → Option Nat
  | 0,_ => none
  | f+1,i =>
    if i = x then some k else
    match get c i with
    | some (.num n) => some n
    | some (.op o [a,b]) => do
      if o == .exp then none else return o.eval [← probe c x k f a, ← probe c x k f b]
    | some (.ite t a b) => do
      probe c x k f (if (← probe c x k f t) = 0 then b else a)
    | _ => none

def packed (c : Ctx) (w : Nat) (n : Node) : Bool :=
  match n, get c w with
  | .aget a x, some dest =>
    match c.node a with
    | some (.alit xs) =>
      let entries := fun y => (List.range xs.length).all fun k => probe c x k 9 y == some (nth xs k)
      match dest with
      | .ite t y z =>
        match get c t with
        | some (.op .lt [i,l]) => i == x && lit c l == some xs.length && lit c z == some 0 && entries y
        | _ => false
      | .op .. =>
        match upper c 12 x with
        | some m => decide (m < xs.length) && entries w
        | _ => false
      | _ => false
    | _ => false
  | _,_ => false

-- A literal span can be staged as a stable word with a one-byte overlay.
-- Compare the actual bytes, leaving the ordinary memory checker to validate
-- the placement and lifetime of each piece.
def overlay (c : Ctx) (x y : Nat) (a b : Nat × Nat) (xs : List Nat) (as_ : List (Nat × Nat))
    (ys : List Nat) (bs : List (Nat × Nat)) : Bool :=
  match ys, bs with
      | z :: u :: zs, d :: e :: ds =>
        match lit c x, lit c y, lit c z, lit c u with
        | some X, some Y, some Z, some U =>
          decide (xs = zs ∧ as_ = ds ∧ cutBytes [X] [a] = cutBytes [Y,Z,U] [b,d,e])
        | _, _, _, _ => false
      | _, _ => false

def recut (c : Ctx) : List Nat → List (Nat × Nat) → List Nat → List (Nat × Nat) → Bool
  | x :: xs, a :: as_, y :: ys, b :: bs =>
    if x = y ∧ a = b then recut c xs as_ ys bs
    else overlay c x y a b xs as_ ys bs
  | _, _, _, _ => false

theorem recut_ok {c : Ctx} {r v} (h : Values c r v) (xs as_ ys bs)
    (ok : recut c xs as_ ys bs = true) :
    cutBytes (xs.map v) as_ = cutBytes (ys.map v) bs := by
  induction xs generalizing as_ ys bs with
  | nil => cases ok
  | cons x xs ih =>
    cases as_ with | nil => cases ok | cons a as_ =>
    cases ys with | nil => cases ok | cons y ys =>
    cases bs with | nil => cases ok | cons b bs =>
    rw [recut] at ok
    split at ok
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      simp only [List.map,cutBytes,ih _ _ _ ok]
    · unfold overlay at ok
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i X Y Z U hx hy hz hu
      obtain ⟨rfl,rfl,bytes⟩ := of_decide_eq_true ok
      simp only [List.map,h.litEq hx,h.litEq hy,h.litEq hz,h.litEq hu,cutBytes,
        List.append_nil] at bytes ⊢
      rw [bytes]
      simp only [List.append_assoc]

-- Both buffers must have room, and every observed word must have
-- matching stores. The old contents beyond the prefix are irrelevant.
def roomFor (c : Ctx) (a k : Nat) : Bool :=
  match get c (aroot c (a+1) a) with
  | some (.anew n _) => match lit c n with
    | some len => decide (k ≤ len)
    | _ => false
  | _ => false

def overwritten (c : Ctx) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, a, b =>
    match get c a, get c b with
    | some (.aset x i v), some (.aset y j w) =>
      decide (i = j ∧ v = w) && isNum c i k && overwritten c k x y
    | _, _ => false

def samePrefix (c : Ctx) (a b n : Nat) : Bool :=
  match lit c n with
  | some bytes =>
    let k := (bytes+31)/32
    decide (k ≤ 64) && overwritten c k a b && roomFor c a k && roomFor c b k
  | _ => false

def matchesNode (c : Ctx) (r : Option Nat) (w : Nat) (n n' : Node) : Bool :=
  decide (n = n') || version c n n' || packed c w n || match n with
  | .pre p status [.bytePrefix a n] lane => match n' with
    | .pre q flag [.bytePrefix b m] out =>
      decide (p = q ∧ status = flag ∧ n = m ∧ lane = out) && samePrefix c a b n
    | _ => false
  | .hash xs cs => match n' with
    | .hash ys ds => recut c xs cs ys ds
    | _ => false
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
    | _ => match get c (aroot c (a+1) a) with
      | some (.anew n _) => scalar n' && small c r w && decide (n = w)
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
  branch e := by
    have l := readsB_sound _ (lookup e).2
    exact den_ite _ _ _ _ _ (ctx_node hi (lookup e).1) l.1 l.2.1 l.2.2
  word e := isWordNode_sound hi e
  hash e := by
    rw [den_hash _ _ _ _ _ (ctx_node hi (lookup e).1) (readsB_sound _ (lookup e).2)]
    exact Nat.mod_lt _ (by decide)
  keccak e := by
    rw [den_keccak _ _ _ _ _ (ctx_node hi (lookup e).1) (readsB_sound _ (lookup e).2)]
    exact Nat.mod_lt _ (by decide)
  counter e h := by rw [den_wvar _ _ _ _ _ (ctx_node hi e)]; exact hb _ h

/-- Unlike slot, the range proof is a separate obligation at the
    instruction. This also handles array parameters and dynamic indices. -/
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

theorem probe_ok {c : Ctx} (hc : CtxOk ir c) (x : Nat) :
    ∀ f i k, probe c x (den μ cd L env ir x) f i = some k → den μ cd L env ir i = k
  | 0,_,_,e => by cases e
  | f+1,i,k,e => by
    simp only [probe] at e
    split at e
    · subst i; exact Option.some.inj e
    split at e
    · cases e; exact den_num _ _ _ _ _ (ctx_node hc (lookup (by assumption)).1)
    · rename_i o a b hn
      split at e
      · cases e
      obtain ⟨m,hm,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨n,hn',e⟩ := Option.bind_eq_some_iff.mp e
      cases e
      rw [den_op μ cd L env ir (ctx_node hc (lookup hn).1) (readsB_sound _ (lookup hn).2)]
      simp only [List.map, probe_ok hc x f a m hm, probe_ok hc x f b n hn']
    · rename_i t a b hn
      obtain ⟨m,hm,e⟩ := Option.bind_eq_some_iff.mp e
      have lt := readsB_sound _ (lookup hn).2
      rw [den_ite μ cd L env ir (ctx_node hc (lookup hn).1) lt.1 lt.2.1 lt.2.2,probe_ok hc x f t m hm]
      split <;> simp only [*, ite_eq_left] at e <;> exact probe_ok hc x f _ k e
    · cases e

theorem packed_ok (hi : CtxOk ir t.dst) {w n} (h : packed t.dst w n = true) :
    atNode μ cd L env ir w = result μ cd L env (eval μ cd L env ir).1 (eval μ cd L env ir).2 n := by
  unfold packed at h
  split at h <;> try contradiction
  rename_i a x dest hd
  split at h <;> try contradiction
  rename_i xs ha
  let v := den μ cd L env ir
  have hv : Values t.dst none v := values hi (by simp [Bound])
  have entry : ∀ y, ((List.range xs.length).all fun k =>
      probe t.dst x k 9 y == some (nth xs k)) = true → v x < xs.length → v y = nth xs (v x) :=
    fun y e lt => probe_ok hi x 9 y _ (eq_of_beq (List.all_eq_true.mp e _ (List.mem_range.mpr lt)))
  have goal : result μ cd L env (eval μ cd L env ir).1 (eval μ cd L env ir).2 (.aget a x) =
      ((nth xs (v x),[]),none) := by
    change ((nth (aden μ cd L env ir a) (v x), []),none) = _
    rw [aden_alit _ _ _ _ _ (ctx_node hi ha)]
  rw [goal]
  dsimp only at h
  split at h
  · rename_i p y z
    split at h <;> try contradiction
    rename_i i l hp
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨rfl,hl⟩,hz⟩,he⟩ := h
    rw [expose hi hd]
    change ((if v p = 0 then v z else v y, []), none) = _
    simp only [hv.op hp,List.map,Op.eval,hv.litEq hl,hv.litEq hz]
    by_cases lt : v i < xs.length
    · simp [lt,entry y he lt]
    · simp [lt,nth_past xs _ (Nat.le_of_not_gt lt)]
  · split at h <;> try contradiction
    rename_i m hm
    have hw := entry w (Bool.and_eq_true_iff.mp h).2
      (Nat.lt_of_le_of_lt (upper_ok hv 12 x m hm) (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1))
    rw [← hw,expose hi hd]
    exact Prod.ext (Prod.ext (hv.op hd).symm rfl) rfl
  · cases h

private theorem roomFor_ok {c : Ctx} (hc : CtxOk ir c) {a k} (h : roomFor c a k = true) :
    k ≤ (aden μ cd L env ir a).length := by
  unfold roomFor at h
  split at h <;> try contradiction
  rename_i n z ha
  split at h <;> try contradiction
  rename_i l hl
  have lt := readsB_sound _ (lookup ha).2
  unfold lit at hl
  split at hl <;> try contradiction
  cases hl
  rw [← aroot_len hc (a+1) a, aden_anew μ cd L env ir (ctx_node hc (lookup ha).1) lt.1 lt.2,
    List.length_replicate, den_num μ cd L env ir (ctx_node hc (by assumption))]
  exact of_decide_eq_true h

private theorem take_set (xs : List Nat) (v k : Nat) (h : k < xs.length) :
    (setAt xs k v).take (k+1) = xs.take k ++ [v] := by
  induction k generalizing xs with
  | zero => cases xs <;> simp_all [setAt]
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons x xs => simp [setAt, ih xs (by simpa using h)]

private theorem overwritten_ok {c : Ctx} (hc : CtxOk ir c) :
    ∀ k a b, overwritten c k a b = true →
      k ≤ (aden μ cd L env ir a).length → k ≤ (aden μ cd L env ir b).length →
      (aden μ cd L env ir a).take k = (aden μ cd L env ir b).take k
  | 0, _, _, _, _, _ => by simp
  | k+1, a, b, h, la, lb => by
    simp only [overwritten] at h
    split at h <;> try contradiction
    rename_i x i v y j w ha hb
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,hi⟩,h⟩ := h
    have l := readsB_sound _ (lookup ha).2
    have r := readsB_sound _ (lookup hb).2
    rw [aden_aset μ cd L env ir (ctx_node hc (lookup ha).1) l.1 l.2.1 l.2.2,
        isNum_sound hc hi] at la ⊢
    rw [aden_aset μ cd L env ir (ctx_node hc (lookup hb).1) r.1 r.2.1 r.2.2,
        isNum_sound hc hi] at lb ⊢
    rw [setAt_length] at la lb
    rw [take_set _ _ _ la, take_set _ _ _ lb, overwritten_ok hc k x y h (by omega) (by omega)]

private theorem byte_take (xs : List Nat) (n k : Nat) (h : n ≤ 32*k) :
    (xs.flatMap wordBytes).take n = ((xs.take k).flatMap wordBytes).take n := by
  by_cases e : xs.length ≤ k
  · rw [List.take_of_length_le e]
  have len : ∀ ys : List Nat, (ys.flatMap wordBytes).length = 32 * ys.length := by
    intro ys
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp [wordBytes, Nat.mul_add, Nat.add_comm]
  have bound : n ≤ ((xs.take k).flatMap wordBytes).length := by
    rw [len,List.length_take,Nat.min_eq_left (by omega)]
    exact h
  conv => lhs; rw [← List.take_append_drop k xs, List.flatMap_append, List.take_append_of_le_length bound]

private theorem samePrefix_ok (hc : CtxOk ir t.dst) (hb : Bound r env)
    {a b n} (h : samePrefix t.dst a b n = true) :
    ((aden μ cd L' env ir a).flatMap wordBytes).take (den μ cd L' env ir n) =
    ((aden μ cd L' env ir b).flatMap wordBytes).take (den μ cd L' env ir n) := by
  unfold samePrefix at h
  split at h <;> try contradiction
  rename_i bytes hl
  simp only [Bool.and_eq_true] at h
  have eq := overwritten_ok (μ := μ) (cd := cd) (L := L') (env := env) hc _ _ _
    h.1.1.2 (roomFor_ok hc h.1.2) (roomFor_ok hc h.2)
  have le : bytes ≤ 32*((bytes+31)/32) := by omega
  rw [(values hc hb).litEq hl, byte_take _ _ _ le, eq, ← byte_take _ _ _ le]

theorem match_ok (hi : CtxOk ir t.dst) (hb : Bound r env) {w n n'}
    (hd : get t.dst w = some n') (e : matchesNode t.dst r w n n' = true) :
    atNode μ cd L' env ir w = result μ cd L' env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 n := by
  simp only [matchesNode, Bool.or_eq_true, decide_eq_true_eq] at e
  rcases e with ((rfl | hv) | hp) | e
  · exact expose hi hd
  · exact (expose hi hd).trans (version_ok hi hv)
  · exact packed_ok hi hp
  split at e
  · rename_i p status a n lane
    split at e <;> try contradiction
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨rfl,rfl,rfl,rfl⟩,h⟩ := e
    have eq := samePrefix_ok (μ := μ) (cd := cd) (L' := L') hi hb h
    unfold aden den at eq
    rw [expose hi hd]
    simp only [result,evalNode,failureAt,List.flatMap_cons,List.flatMap_nil,List.append_nil,partBytes,eq]
  · rename_i xs cs
    split at e <;> try contradiction
    rename_i ys ds
    rw [expose hi hd]
    have eq := recut_ok (values (μ := μ) (cd := cd) (L' := L') hi hb) xs cs ys ds e
    change ((cd.chain.hash (cutBytes (ys.map (den μ cd L' env ir)) ds) % W, []), none) =
      ((cd.chain.hash (cutBytes (xs.map (den μ cd L' env ir)) cs) % W, []), none)
    rw [eq]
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
    · split at e
      · rename_i n v ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        have hl := readsB_sound _ (lookup ha).2
        have hw := small_ok (values (μ := μ) (cd := cd) (L' := L') hi hb) e.1.2
        have tail : (atNode μ cd L' env ir w).1.2 = [] ∧ (atNode μ cd L' env ir w).2 = none := by
          rw [expose hi hd]
          have h := e.1.1
          cases n' <;> first | exact ⟨rfl,rfl⟩ | cases h
        refine Prod.ext (Prod.ext ?_ tail.1) tail.2
        change den μ cd L' env ir w = (aden μ cd L' env ir a).length % W
        rw [← aroot_len hi (a+1) a, aden_anew μ cd L' env ir (ctx_node hi (lookup ha).1) hl.1 hl.2,
          List.length_replicate, e.2, Nat.mod_eq_of_lt hw]
      · cases e
  · cases e

def Agree (μ : Nat) (cd : Call) (L L' : Loops) (env : Env) (g ir : List Node) (t : Cert) (n : Nat) :=
  ∀ i, i < n → atNode μ cd L' env ir (t.atN i) = atNode μ cd L env g i

def Position (μ : Nat) (cd : Call) (L L' : Loops) (env : Env) (ir : List Node) (t : Cert) (i : Nat) :=
  ∃ n, get t.src i = some n ∧ atNode μ cd L' env ir (t.atN i) =
    result μ cd L env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 (n.sent t.atN t.atN)

theorem agreeOf (hg : CtxOk g t.src)
    (ok : ∀ i, i < lo → Position μ cd L L' env ir t i) :
    Agree μ cd L L' env g ir t lo := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro lt
    obtain ⟨n,hn,eq⟩ := ok i lt
    rw [eq, expose hg hn]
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

theorem agree (hl : Rel ls L L') (hg : CtxOk g t.src) (hi : CtxOk ir t.dst) (hb : Bound r env)
    (ok : Passed t ls r 0 lo) : Agree μ cd L L' env g ir t lo := by
  apply agreeOf hg
  intro i lt
  have e := ok i (Nat.zero_le _) lt
  unfold check at e
  split at e
  · rename_i n n' hn hd
    simp only [Bool.and_eq_true] at e
    exact ⟨n,hn,(match_ok hi hb hd e.2).trans (related hl hi _ e.1)⟩
  · cases e

variable {n : Nat}

theorem Agree.word (h : Agree μ cd L L' env g ir t n) {i} (e : i < n) :
    nth (eval μ cd L' env ir).1 (t.atN i) = nth (eval μ cd L env g).1 i :=
  congrArg (fun u => u.1.1) (h i e)

end Tarn.Kernel.Simplify
