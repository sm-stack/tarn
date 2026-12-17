/-
Check the optimizer's first graph against the source, before either
lowering. Each mapped position agrees on the word, the array and any
failure. A body relying on its counter bound may only be entered as a
loop with a checked word count. No invariant on array entries is assumed.
-/
import Adder.Proof.Simplify
import Adder.Proof.Region
import Adder.Proof.Facts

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
def writer (c : Ctx) (x : Nat) : Nat → Nat → Option Nat
  | 0,_ => none
  | f+1,a => match get c a with
    | some (.aset b i v) =>
      if i = x then some v else
      match lit c x, lit c i with
      | some k,some j => if k = j then some v else writer c x f b
      | _,_ => none
    | _ => none

theorem writer_ok {c : Ctx} (hc : CtxOk ir c) (x : Nat) :
    ∀ f a v, writer c x f a = some v →
      den μ cd L env ir x < (aden μ cd L env ir a).length →
      nth (aden μ cd L env ir a) (den μ cd L env ir x) = den μ cd L env ir v
  | 0,_,_,h => by cases h
  | f+1,a,v,h => by
    simp only [writer] at h
    split at h <;> try contradiction
    rename_i b i y ha
    have l := readsB_sound _ (lookup ha).2
    rw [aden_aset _ _ _ _ _ (ctx_node hc (lookup ha).1) l.1 l.2.1 l.2.2,setAt_length]
    intro lt
    split at h
    · subst i; cases h; exact nth_setAt_same _ _ _ lt
    split at h <;> try contradiction
    rename_i k j hx hi
    have val : Values c none (den μ cd L env ir) :=
      values (t := ⟨c,c,.nil⟩) hc (by simp [Bound])
    split at h
    · cases h; subst j
      rw [val.litEq hx,val.litEq hi,← val.litEq hx]
      exact nth_setAt_same _ _ _ lt
    · rw [nth_setAt_other _ _ _ _ (by rw [val.litEq hx,val.litEq hi]; assumption)]
      exact writer_ok hc x f b v h lt

def forwardOk (μ : Nat) (c : Ctx) (r x a : Nat) (s t : CState) : Bool :=
  match c.instr s.pc, s.tags, writer c x 32 a with
  | some (.jumpdest,len), tag::ts, some y =>
    decide (get c r = some (.aget a x) ∧ exactIs μ c tag y = true ∧ t = ⟨s.pc+len,.is r::ts,s.mem⟩)
  | _,_,_ => false

theorem forward_to [Modulus μ] {c : Ctx} {Q : Machine → Prop} {r x a : Nat} {s t : CState}
    (hc : CtxOk ir c) (hq : Back cd c.code Q) (h : forwardOk μ c r x a s t = true)
    (hf : Within μ cd L env ir [(x,a)]) {m : Machine} (hm : AState μ cd L env ir s m)
    (k : ∀ m', AState μ cd L env ir t m' → Q m') : Q m := by
  unfold forwardOk at h
  split at h <;> try contradiction
  rename_i len tag ts y hi ht hw
  obtain ⟨hr,hy,rfl⟩ := of_decide_eq_true h
  obtain ⟨⟨pc,hs,mem⟩,regs⟩ := hm
  rw [ht] at hs
  obtain ⟨v,sl,he,hv,rest⟩ := rel_cons hs
  obtain ⟨eq,lt⟩ := exactIs_sound hc hv hy
  apply hq m ⟨s.pc+len,m.stack,m.mem⟩
  · unfold Adder.step
    rw [pc,instr_decode hc hi]
    rfl
  apply k
  refine ⟨⟨rfl,?_,mem⟩,regs⟩
  simp only [he]
  refine ⟨⟨?_,lt⟩,rest⟩
  have l := readsB_sound _ (lookup hr).2
  rw [den_aget _ _ _ _ _ (ctx_node hc (lookup hr).1) l.1 l.2,
    writer_ok hc x 32 a y hw (hf x a (by simp)),eq]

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

def asks (f : Nat → Nat) (n : Nat) : List Req → List Req → Bool
  | [], [] => true
  | .nonzero i a xs :: rs, .nonzero j b ys :: ss =>
    decide (i < n ∧ j = f i ∧ a = b ∧ ys = xs.map f) && xs.all (· < n) && asks f n rs ss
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
  | .nonzero i a xs :: rs, .nonzero j b ys :: ss, e => by
    simp only [asks, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨l,rfl,rfl,rfl⟩,hx⟩,e⟩ := e
    have he : (xs.map t.atN).map (nth (eval μ cd L' env ir).1) =
        xs.map (nth (eval μ cd L env g).1) := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => h.word (of_decide_eq_true (List.all_eq_true.mp hx i hi))
    have payload := congrArg (List.flatMap wordBytes) he
    simp only [List.flatMap_map] at payload
    simp only [firstFailure, List.flatMap_map, payload, h.word l, h.asksEq rs ss e]
  | .ran i :: rs, .ran j :: ss, e => by
    simp only [asks, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨l,rfl⟩,e⟩ := e
    simp only [firstFailure, h.failed l, h.asksEq rs ss e]
  | .ranIf x i :: rs, .ranIf y j :: ss, e => by
    simp only [asks, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨l,rfl,k,rfl⟩,e⟩ := e
    simp only [firstFailure, h.failed l, h.word k, h.asksEq rs ss e]
  | [], _ :: _, e | _ :: _, [], e => by simp [asks] at e
  | .nonzero .. :: _, .ran .. :: _, e | .nonzero .. :: _, .ranIf .. :: _, e
  | .ran .. :: _, .nonzero .. :: _, e | .ran .. :: _, .ranIf .. :: _, e
  | .ranIf .. :: _, .nonzero .. :: _, e | .ranIf .. :: _, .ran .. :: _, e => by simp [asks] at e

/-- A failure flag may be the input of ISZERO or the negation of the
    requirement itself. Only its zero/nonzero status matters. -/
def negates (c : Ctx) (i x : Nat) : Bool :=
  isOp c i .iszero [x] || isOp c x .iszero [i]

theorem negates_ok {c : Ctx} {v : Nat → Nat} (h : Values c r v) {i x}
    (e : negates c i x = true) : v x = 0 ↔ v i ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp e with e | e <;>
    simp only [h.eqOp e, List.map, Op.eval] <;> split <;> simp_all

-- A square that fits also guarantees the double fits. Retain the
-- existing guard when its OR already includes the high half.
def coversDouble (c : Ctx) (i j : Nat) : Bool :=
  match get c i, get c j with
  | some (.op .iszero [a]), some (.op .iszero [b]) =>
    match get c a, get c b with
    | some (.op .or [s,_]), some (.op .lt [d,y]) =>
      match get c s with
      | some (.op .shr [k,x]) => lit c k == some 128 && x == y && twice c d y
      | _ => false
    | _, _ => false
  | _, _ => false

theorem coversDouble_ok {c : Ctx} {v : Nat → Nat} (h : Values c r v) {i j}
    (e : coversDouble c i j = true) (hi : v i ≠ 0) : v j ≠ 0 := by
  unfold coversDouble at e
  split at e <;> try contradiction
  rename_i ha hb
  split at e <;> try contradiction
  rename_i hor hlt
  split at e <;> try contradiction
  rename_i k x hs
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨hk,rfl⟩,hd⟩ := e
  simp only [h.op ha, h.op hor, List.map, Op.eval] at hi
  split at hi <;> try contradiction
  rename_i hz
  have zero := (Nat.or_eq_zero_iff.mp hz).1
  simp only [h.op hs, List.map, Op.eval, h.litEq hk, ite_eq_left (show 128 < 256 by decide)] at zero
  have bound : v x < 2^128 := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < 2^128 by decide)).mp (show v x / 2^128 < 1 by omega)
    omega
  have fit : v x * 2 < W := by unfold W; omega
  simp [h.op hb, h.op hlt, Op.eval, twice_ok h hd, Nat.mod_eq_of_lt fit] <;> omega

def joined (c : Ctx) (i j w : Nat) : Bool :=
  (w == i && coversDouble c i j) || match get c w with
  | some (.op .iszero [z]) =>
    match get c z with
    | some (.op .or [a,b]) => negates c i a && negates c j b
    | _ => false
  | _ => false

theorem joined_ok {c : Ctx} {v : Nat → Nat} (h : Values c r v) {i j w}
    (e : joined c i j w = true) : v w ≠ 0 ↔ v i ≠ 0 ∧ v j ≠ 0 := by
  unfold joined at e
  rcases Bool.or_eq_true_iff.mp e with e | e
  · obtain ⟨hw,hc⟩ := Bool.and_eq_true_iff.mp e
    rw [eq_of_beq hw]
    exact ⟨fun hi => ⟨hi, coversDouble_ok h hc hi⟩, And.left⟩
  split at e <;> try contradiction
  rename_i hw
  split at e <;> try contradiction
  rename_i hz
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
  rw [← negates_ok h a, ← negates_ok h b, h.op hw]
  simp only [List.map, Op.eval, h.op hz]
  rw [← Nat.or_eq_zero_iff]
  split <;> simp_all

/-- Zero advances one requirement. A positive entry proposes a new
    guard for the next two. Calls (including guarded calls) are barriers. -/
def joinRun (c : Ctx) : List Nat → List Req → List Req
  | [], rs => rs
  | _ :: _, [] => []
  | 0 :: edits, q :: rs => q :: joinRun c edits rs
  | (w+1) :: edits, .nonzero i a xs :: .nonzero j b ys :: rs =>
    if a == b && xs == ys && joined c i j w then
      joinRun c edits (.nonzero w a xs :: rs)
    else .nonzero i a xs :: .nonzero j b ys :: rs
  | _ :: _, rs => rs

theorem joinRun_ok {c : Ctx} {vs : List Nat} (h : Values c r (nth vs))
    (ar : List (List Nat)) (L : Loops) (g : List Node) (edits : List Nat) (rs : List Req) :
    firstFailure L g vs ar (joinRun c edits rs) = firstFailure L g vs ar rs := by
  induction edits generalizing rs with
  | nil => rfl
  | cons w edits ih =>
    unfold joinRun
    split <;> try rfl
    · rename_i q qs eq
      cases eq
      cases q <;> simp only [firstFailure, ih]
    · rename_i eq
      cases eq
      split
      · rename_i e
        simp only [Bool.and_eq_true, beq_iff_eq] at e
        obtain ⟨⟨rfl,rfl⟩,join⟩ := e
        rw [ih]
        have hj := joined_ok h join
        simp only [firstFailure]
        split
        · rename_i hw
          split
          · rfl
          · rename_i hi
            split
            · rfl
            · exact False.elim (hj.mpr ⟨hi, by assumption⟩ hw)
        · rename_i hw
          rw [ite_eq_right (hj.mp hw).1, ite_eq_right (hj.mp hw).2]
      · rfl

-- A nonzero wrapped product proves both factors nonzero even for
-- unbounded frame inputs. Forget these facts at every call boundary.
private def factors (c : Ctx) (i : Nat) : List Nat :=
  match get c i with
  | some (.op .mul [x,y]) => [x,y]
  | _ => []

private def prune (c : Ctx) (known : List Nat) : List Req → List Req
  | [] => []
  | .nonzero i d xs :: rs =>
    if known.contains i then prune c known rs
    else .nonzero i d xs :: prune c (factors c i ++ known) rs
  | q :: rs => q :: prune c [] rs

private theorem prune_ok {c : Ctx} {vs : List Nat} (h : Values c r (nth vs))
    (ar : List (List Nat)) (L : Loops) (g : List Node) (rs : List Req)
    (known : List Nat) (ok : ∀ i ∈ known, nth vs i ≠ 0) :
    firstFailure L g vs ar (prune c known rs) = firstFailure L g vs ar rs := by
  induction rs generalizing known with
  | nil => rfl
  | cons q rs ih =>
    have empty := ih [] (by simp)
    cases q with
    | ran | ranIf => simp only [prune, firstFailure, empty]
    | nonzero i d xs =>
      simp only [prune]
      split
      · rename_i hi
        rw [ih known ok, firstFailure, ite_eq_right (ok i (List.mem_of_elem_eq_true hi))]
      · simp only [firstFailure]
        split
        · rfl
        · rename_i nz
          apply ih
          intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · unfold factors at hj
            split at hj <;> try contradiction
            rename_i hm
            simp only [h.op hm, List.map, Op.eval] at nz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl <;> intro z <;> simp [z] at nz
          · exact ok j hj

def coalesce (c : Ctx) (edits : List Nat) (rs : List Req) : List Req :=
  if edits.isEmpty then rs else joinRun c edits (prune c [] rs)

theorem coalesce_ok {c : Ctx} {vs : List Nat} (h : Values c r (nth vs))
    (ar : List (List Nat)) (L : Loops) (g : List Node) (edits : List Nat) (rs : List Req) :
    firstFailure L g vs ar (coalesce c edits rs) = firstFailure L g vs ar rs := by
  unfold coalesce
  split
  · rfl
  · exact (joinRun_ok h ar L g edits _).trans (prune_ok h ar L g rs [] (by simp))

def ends (t : Cert) (n : Nat) (a b : Body) : Bool :=
  decide (b.next = a.next.map t.atN ∧ b.anext = a.anext.map t.atN ∧ b.stop = a.stop.map t.atN) &&
    allBelowB n (a.next ++ a.anext ++ a.stop.toList) && asks t.atN n a.requires b.requires

/-- A plain MAP preserves the mapped requirements directly. A JOIN
    additionally supplies their pre-merge list and a checked edit script. -/
def Converts (ls : List Nat) (r : Option Nat) (a b : Body)
    (mappedReqs : List Req := b.requires) (edits : List Nat := []) : Prop :=
  ∃ (t : Cert) (n : Nat), CtxOk a.nodes t.src ∧ CtxOk b.nodes t.dst ∧ Passed t ls r 0 n ∧
    ends t n a ⟨b.nodes, b.next, b.anext, mappedReqs, b.stop⟩ = true ∧ coalesce t.dst edits mappedReqs = b.requires

variable {a b : Body} {mappedReqs : List Req} {edits : List Nat}

def runBody (μ : Nat) (cd : Call) (L : Loops) (env : Env) (a : Body) :=
  let v := eval μ cd L env a.nodes
  (firstFailure L a.nodes v.1 v.2 a.requires, a.next.map (nth v.1),
   a.anext.map (anth v.2), a.stop.map (nth v.1))

theorem Agree.run (h : Agree μ cd L L' env a.nodes b.nodes t n) (he : ends t n a b = true) :
    runBody μ cd L' env b = runBody μ cd L env a := by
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

theorem Converts.run (e : Converts ls r a b mappedReqs edits) (hl : Rel ls L L') (hb : Bound r env) :
    runBody μ cd L' env b = runBody μ cd L env a := by
  obtain ⟨t,n,hg,hi,ok,he,hreq⟩ := e
  have h := agree (μ := μ) (cd := cd) hl hg hi hb ok
  refine Eq.trans ?_ (h.run (b := ⟨b.nodes, b.next, b.anext, mappedReqs, b.stop⟩) he)
  have hv := values (μ := μ) (cd := cd) (L' := L') (env := env) (r := none) hi (by intro j hj; cases hj)
  unfold runBody
  rw [← hreq]
  exact Prod.ext (coalesce_ok hv _ _ _ _ _) rfl

def boundAt (ls : List Nat) (i : Nat) (a : Body) : Option Nat :=
  if ls.contains i then some a.next.length else none

theorem turnOf (eq : runBody μ cd L' (loopEnv a.next.length σ k) b =
    runBody μ cd L (loopEnv a.next.length σ k) a) :
    turn μ cd L' b k σ = turn μ cd L a k σ := by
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

theorem Converts.turnEq {i : Nat} (e : Converts ls (boundAt ls i a) a b mappedReqs edits) (hl : Rel ls L L')
    (k : Nat) (hk : ls.contains i = true → k < W) (σ : St) :
    turn μ cd L' b k σ = turn μ cd L a k σ := by
  have hb : Bound (boundAt ls i a) (loopEnv a.next.length σ k) := by
    intro j hj
    unfold boundAt at hj
    split at hj
    · cases hj; simp [loopEnv, hk (by assumption)]
    · cases hj
  have eq := e.run (μ := μ) (cd := cd) hl hb
  exact turnOf eq

theorem Converts.turnsEq {i : Nat} (e : Converts ls (boundAt ls i a) a b mappedReqs edits) (hl : Rel ls L L') :
    ∀ k σ, (ls.contains i = true → k < W) → turns μ cd L' b k σ = turns μ cd L a k σ
  | 0, _, _ => rfl
  | k+1, σ, hk => by
    rw [turns, turns, e.turnEq hl _ hk]
    cases turn μ cd L a (k+1) σ with
    | go s => exact e.turnsEq hl k s fun x => Nat.lt_trans (Nat.lt_succ_self k) (hk x)
    | _ => rfl

theorem callOf (eq : runBody μ cd L' (callEnv σ) b = runBody μ cd L (callEnv σ) a) :
    applied μ cd L' b σ = applied μ cd L a σ := by
  exact congrArg (fun (p : Option (List Nat) × List Nat × List (List Nat) × Option Nat) =>
    match p.1 with
    | some d => Ended.failed d
    | none => Ended.done ⟨p.2.1,p.2.2.1⟩) eq

theorem Converts.callEq {i : Nat} (e : Converts ls (boundAt ls i a) a b mappedReqs edits) (hl : Rel ls L L')
    (σ : St) (hi : ls.contains i = false) : applied μ cd L' b σ = applied μ cd L a σ := by
  have hb : Bound (boundAt ls i a) (callEnv σ) := by unfold boundAt; rw [hi]; simp [Bound]
  have eq := e.run (μ := μ) (cd := cd) hl hb
  exact callOf eq

variable {bs ds : List Body}

theorem initial (ls : List Nat) (μ : Nat) (cd : Call) (bs ds : List Body) :
    Rel ls (loopsBelow μ cd bs 0) (loopsBelow μ cd ds 0) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Rel.extend (h : Rel ls (loopsBelow μ cd bs n) (loopsBelow μ cd ds n))
    (ha : bodyAt bs n = some a) (hb : bodyAt ds n = some b) (e : Converts ls (boundAt ls n a) a b mappedReqs edits) :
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

theorem soundOf {k d : Compiled} (cd : Call) (hm : d.modulus = k.modulus)
    (eq : runBody k.modulus cd (loopsOf k.modulus cd d.bodies) noEnv (top d) =
          runBody k.modulus cd (loopsOf k.modulus cd k.bodies) noEnv (top k)) :
    d.outcome cd = k.outcome cd ∧ d.denote cd = k.denote cd := by
  simp only [runBody, top, Prod.mk.injEq] at eq
  unfold Compiled.outcome Compiled.denote outcomeOf
  rw [hm]
  simp only [eq.1, eq.2.1]
  exact ⟨trivial, eq.2.1⟩

theorem sound {k d : Compiled} (cd : Call) (hm : d.modulus = k.modulus)
    (h : Rel ls (loopsOf k.modulus cd k.bodies) (loopsOf k.modulus cd d.bodies))
    (e : Converts ls none (top k) (top d) mappedReqs edits) :
    d.outcome cd = k.outcome cd ∧ d.denote cd = k.denote cd := by
  have eq := e.run (cd := cd) (μ := k.modulus) (env := noEnv) h (by simp [Bound])
  exact soundOf cd hm eq

/-! Local loop edits. Bodies in `skip` have changed their calling convention.
Every reference to one must discharge a site proof, even in a dead unit. -/
structure Sync (skip : List Nat) (L L' : Loops) : Prop where
  loop : ∀ i, skip.contains i = false → ∀ r s, L'.turned i r s = L.turned i r s
  call : ∀ i, skip.contains i = false → ∀ s, L'.called i s = L.called i s

variable {skip : List Nat}

def visible (skip : List Nat) : Node → Bool
  | .loop i .. | .call i .. => !(skip.contains i)
  | _ => true

theorem Sync.one (h : Sync skip L L') (v a) (x : Node) (e : visible skip x = true) :
    result μ cd L' env v a x = result μ cd L env v a x := by
  cases x with
  | loop i _ _ _ _ => simp only [result, evalNode, failureAt, h.loop i (by simpa [visible] using e)]
  | call i _ _ _ => simp only [result, evalNode, failureAt, h.call i (by simpa [visible] using e)]
  | _ => rfl

theorem Sync.evalEq (h : Sync skip L L') (e : g.all (visible skip) = true) :
    eval μ cd L' env g = eval μ cd L env g := by
  suffices ∀ v a, evalFrom μ cd L' env g v a = evalFrom μ cd L env g v a from this [] []
  induction g with
  | nil => intros; rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at e
    intro v a
    have hx := congrArg Prod.fst (h.one (μ := μ) (cd := cd) (env := env) v a x e.1)
    simp only [result] at hx
    rw [evalFrom, evalFrom, hx, ih e.2]

theorem Sync.same (h : Sync skip L L') (e : a.nodes.all (visible skip) = true) (env : Env) :
    runBody μ cd L' env a = runBody μ cd L env a := by
  have atEq (g : List Node) (eg : g.all (visible skip) = true) (v ar) (i : Nat) :
      (nodeAt g i).bind (failureAt L' v ar) = (nodeAt g i).bind (failureAt L v ar) := by
    induction g generalizing i with
    | nil => cases i <;> rfl
    | cons x xs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at eg
      cases i with
      | zero => exact congrArg Prod.snd (h.one (μ := μ) (cd := cd) (env := env) v ar x eg.1)
      | succ j => exact ih eg.2 j
  unfold runBody
  rw [h.evalEq e]
  refine Prod.ext ?_ rfl
  dsimp only
  generalize a.requires = rs
  induction rs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp only [firstFailure, atEq _ e, ih]

theorem syncZero (skip : List Nat) (μ : Nat) (cd : Call) (bs ds : List Body) :
    Sync skip (loopsBelow μ cd bs 0) (loopsBelow μ cd ds 0) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem turnsOf (eq : ∀ k s, turn μ cd L' b k s = turn μ cd L a k s) :
    ∀ k s, turns μ cd L' b k s = turns μ cd L a k s
  | 0, _ => rfl
  | k+1, s => by
    rw [turns, turns, eq]
    cases turn μ cd L a (k+1) s with
    | go s' => exact turnsOf eq k s'
    | _ => rfl

theorem Sync.add (h : Sync skip (loopsBelow μ cd bs n) (loopsBelow μ cd ds n))
    (ha : bodyAt bs n = some a) (hb : bodyAt ds n = some b)
    (eq : skip.contains n = false → ∀ env, runBody μ cd (loopsBelow μ cd ds n) env b =
        runBody μ cd (loopsBelow μ cd bs n) env a) :
    Sync skip (loopsBelow μ cd bs (n+1)) (loopsBelow μ cd ds (n+1)) := by
  constructor
  · intro i ei k s
    simp only [loopsBelow, ha, hb]
    split
    · subst i; exact turnsOf (fun _ _ => turnOf (eq ei _)) k s
    · exact h.loop _ ei _ _
  · intro i ei s
    simp only [loopsBelow, ha, hb]
    split
    · subst i; exact callOf (eq ei _)
    · exact h.call _ ei _

def Span (μ : Nat) (cd : Call) (L L' : Loops) (ir : List Node) (t : Cert) (lo hi : Nat) :=
  ∀ env i, lo ≤ i → i < hi → Position μ cd L L' env ir t i

theorem Span.join (x : Span μ cd L L' ir t lo mid) (y : Span μ cd L L' ir t mid hi) :
    Span μ cd L L' ir t lo hi :=
  fun env i a b => if e : i < mid then x env i a e else y env i (by omega) b

def copied (skip : List Nat) (t : Cert) (i : Nat) : Bool :=
  match get t.src i with
  | none => false
  | some x =>
    let y := x.sent t.atN t.atN
    visible skip y && decide (get t.dst (t.atN i) = some y)

theorem Sync.copies (h : Sync skip L L') (hd : CtxOk ir t.dst) (lo hi : Nat)
    (ok : (List.range hi |>.drop lo).all (copied skip t) = true) :
    Span μ cd L L' ir t lo hi := by
  intro env i a b
  have e := List.all_eq_true.mp ok i (by
    have hm : i-lo < ((List.range hi).drop lo).length := by simp; omega
    simpa [Nat.add_sub_of_le a] using List.getElem_mem (l := (List.range hi).drop lo) hm)
  unfold copied at e
  split at e
  · cases e
  · rename_i x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨x,hx,(expose hd e.2).trans (h.one _ _ _ e.1)⟩

theorem Span.run (h : Span μ cd L L' b.nodes t 0 n) (hg : CtxOk a.nodes t.src)
    (he : ends t n a b = true) (env : Env) :
    runBody μ cd L' env b = runBody μ cd L env a :=
  (agreeOf hg (fun i l => h env i (Nat.zero_le _) l)).run he

/-- The body of a peeled loop can refer only to earlier definitions. -/
def earlier (i : Nat) : Node → Bool
  | .loop j .. | .call j .. => decide (j < i)
  | _ => true

theorem liftEval {i : Nat} (h : Sync [] (loopsBelow μ cd bs n) L') (le : i ≤ n)
    (e : g.all (earlier i) = true) :
    eval μ cd L' env g = eval μ cd (loopsBelow μ cd bs i) env g := by
  rw [h.evalEq (by apply List.all_eq_true.mpr; intro x _; cases x <;> rfl)]
  clear h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => rfl
  | succ d ih =>
    let n := i+d
    have le : i ≤ n := Nat.le_add_right _ _
    have hs : Sync [n] (loopsBelow μ cd bs n) (loopsBelow μ cd bs (n+1)) := by
      constructor
      · intro j hj k s
        have hn : j ≠ n := by simpa using hj
        simp only [loopsBelow, ite_eq_right hn]
      · intro j hj s
        have hn : j ≠ n := by simpa using hj
        simp only [loopsBelow, ite_eq_right hn]
    refine Eq.trans ?_ (ih le)
    apply hs.evalEq
    apply List.all_eq_true.mpr
    intro x hx
    have := List.all_eq_true.mp e x hx
    cases x <;> simp [visible, earlier] at * <;> omega

theorem Sync.unfoldLoop {i : Nat} (h : Sync [] (loopsBelow μ cd bs n) L')
    (ha : bodyAt bs i = some a) (lt : i < n)
    (e : a.nodes.all (earlier i) = true) (req : a.requires = []) (r s) :
    (loopsBelow μ cd bs n).turned i r s = turns μ cd L' a r s := by
  rw [turnedBelow_at μ cd ha n lt]
  symm
  apply turnsOf
  intro k σ
  simp only [turn, req, firstFailure, liftEval h (Nat.le_of_lt lt) e]

def stateAt (μ : Nat) (cd : Call) (L : Loops) (env : Env) (ir : List Node) (w a : List Nat) :=
  stOf (eval μ cd L env ir).1 (eval μ cd L env ir).2 w a

theorem unrollLoop {k : Nat} {s s' z : St}
    (e : turn μ cd L a (k+1) s = .go s') (rest : turns μ cd L a k s' = .done z) :
    turns μ cd L a (k+1) s = .done z :=
  (turns_go _ _ _ _ _ _ _ e).trans rest

/-- State produced by one unconditional iteration. -/
def advance (μ : Nat) (cd : Call) (L : Loops) (a : Body) (r : Nat) (s : St) :=
  stateAt μ cd L (loopEnv a.next.length s r) a.nodes a.next a.anext

def group (μ : Nat) (cd : Call) (L : Loops) (a : Body) (start : Nat) (s : St) : Nat → St
  | 0 => s
  | d+1 => advance μ cd L a ((start % W + W - d) % W) (group μ cd L a start s d)

theorem grouped {k : Nat} (req : a.requires = []) (stop : a.stop = none)
    (step : ∀ r s, turn μ cd L' b r s = .go (group μ cd L a (r*k) s k)) :
    ∀ r s, r*k < W → turns μ cd L' b r s = turns μ cd L a (r*k) s
  | 0, s, _ => by rw [Nat.zero_mul]; rfl
  | r+1, s, lt => by
    let start := (r+1)*k
    have aux (d : Nat) (l : d ≤ start) :
        turns μ cd L a start s = turns μ cd L a (start-d) (group μ cd L a start s d) := by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [ih (by omega), show start-d = (start-(d+1))+1 by omega, group]
        have hb : start < W := lt
        rw [Nat.mod_eq_of_lt hb, show start + W - d = start - d + W by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (show start-d < W by omega),
          show start-d = (start-(d+1))+1 by omega]
        apply turns_go
        simp only [turn, req, stop, firstFailure, advance, stateAt, stOf]
    rw [turns_go _ _ _ _ _ _ _ (step (r+1) s), grouped req stop step r _ (by rw [Nat.succ_mul] at lt; omega)]
    have e := aux k (by unfold start; rw [Nat.succ_mul]; omega)
    rw [show start-k = r*k by unfold start; rw [Nat.succ_mul]; omega] at e
    exact e.symm

theorem motion {w v : List Nat}
    (old : ∀ r xs, turn μ cd L a r ⟨w,xs⟩ = .go ⟨w,(advance μ cd L a r ⟨w,xs⟩).arrs⟩)
    (new : ∀ r xs, turn μ cd L' b r ⟨v,xs⟩ = .go ⟨v,(advance μ cd L a r ⟨w,xs⟩).arrs⟩) :
    ∀ r xs, (turns μ cd L' b r ⟨v,xs⟩).arrs = (turns μ cd L a r ⟨w,xs⟩).arrs ∧
            (turns μ cd L' b r ⟨v,xs⟩).failure = (turns μ cd L a r ⟨w,xs⟩).failure
  | 0, _ => ⟨rfl,rfl⟩
  | r+1, xs => by
    rw [turns_go _ _ _ _ _ _ _ (new (r+1) xs), turns_go _ _ _ _ _ _ _ (old (r+1) xs)]
    exact motion old new r _

/-- A site is checked against both the renamed source and the actual
    destination. A counter or argument mismatch cannot be hidden by a map. -/
def renamed (t : Cert) (i : Nat) :=
  (get t.src i).map fun x => x.sent t.atN t.atN

theorem site {i : Nat} {x : Node} (hx : renamed t i = some x)
    (eq : ∀ env, atNode μ cd L' env ir (t.atN i) =
      result μ cd L env (eval μ cd L' env ir).1 (eval μ cd L' env ir).2 x) :
    Span μ cd L L' ir t i (i+1) := by
  intro env j lo hi
  have : j = i := by omega
  subst j
  unfold renamed at hx
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
  exact ⟨y,hy,eq env⟩

variable {i j c d r k : Nat} {ws vs ar : List Nat} {o : Out}

theorem Sync.full (h : Sync [] (loopsBelow μ cd bs n) L') (hd : CtxOk ir t.dst)
    (hx : renamed t i = some (.loop j c ws ar o)) (hc : get t.dst c = some (.num r))
    (ha : bodyAt bs j = some a) (lt : j < n) (e : a.nodes.all (earlier j) = true)
    (req : a.requires = []) (z : Env → St)
    (steps : ∀ env, turns μ cd L' a r (stateAt μ cd L' env ir ws ar) = .done (z env))
    (out : ∀ env, atNode μ cd L' env ir (t.atN i) = (outOf μ (.done (z env)) o, none)) :
    Span μ cd (loopsBelow μ cd bs n) L' ir t i (i+1) := by
  apply site hx
  intro env
  have count := den_num μ cd L' env ir (ctx_node hd (lookup hc).1)
  unfold den at count
  simp only [result, evalNode, failureAt, count, h.unfoldLoop ha lt e req]
  unfold stateAt at steps
  rw [steps, out]
  rfl

theorem chunk (hd : CtxOk ir t.dst)
    (hx : renamed t i = some (.loop j c ws ar o))
    (hy : get t.dst (t.atN i) = some (.loop j d ws ar o))
    (hc : get t.dst c = some (.num (r*k))) (hd' : get t.dst d = some (.num r))
    (ha : bodyAt bs j = some a) (hb : bodyAt ds j = some b) (lt : j < n)
    (req : a.requires = []) (stop : a.stop = none) (bound : r*k < W)
    (step : ∀ x s, turn μ cd (loopsBelow μ cd ds j) b x s =
          .go (group μ cd (loopsBelow μ cd bs j) a (x*k) s k)) :
    Span μ cd (loopsBelow μ cd bs n) (loopsBelow μ cd ds n) ir t i (i+1) := by
  apply site hx
  intro env
  have x := den_num μ cd (loopsBelow μ cd ds n) env ir (ctx_node hd (lookup hc).1)
  have y := den_num μ cd (loopsBelow μ cd ds n) env ir (ctx_node hd (lookup hd').1)
  unfold den at x y
  rw [expose hd hy]
  simp only [result, evalNode, failureAt, x, y, turnedBelow_at μ cd ha n lt,
    turnedBelow_at μ cd hb n lt, grouped req stop step r _ bound]

theorem hoist {p : Nat} (hd : CtxOk ir t.dst)
    (hx : renamed t i = some (.loop j c ws ar (.arr p)))
    (hy : get t.dst (t.atN i) = some (.loop j c vs ar (.arr p)))
    (ha : bodyAt bs j = some a) (hb : bodyAt ds j = some b) (lt : j < n)
    (step : ∀ (L A B : Loops) (env : Env) (x : Nat) (xs : List (List Nat)),
      let w := (stateAt μ cd L env ir ws []).words
      let v := (stateAt μ cd L env ir vs []).words
      let ys := (advance μ cd A a x ⟨w,xs⟩).arrs
      turn μ cd A a x ⟨w,xs⟩ = .go ⟨w,ys⟩ ∧ turn μ cd B b x ⟨v,xs⟩ = .go ⟨v,ys⟩) :
    Span μ cd (loopsBelow μ cd bs n) (loopsBelow μ cd ds n) ir t i (i+1) := by
  apply site hx
  intro env
  let D := loopsBelow μ cd ds n
  let A := loopsBelow μ cd bs j
  let B := loopsBelow μ cd ds j
  have eq := motion (μ := μ) (cd := cd) (a := a) (b := b) (L := A) (L' := B)
    (w := (stateAt μ cd D env ir ws []).words) (v := (stateAt μ cd D env ir vs []).words)
    (fun x xs => (step D A B env x xs).1) (fun x xs => (step D A B env x xs).2)
    (den μ cd D env ir c) ((stateAt μ cd D env ir [] ar).arrs)
  rw [expose hd hy]
  simp only [result, evalNode, failureAt, outOf, turnedBelow_at μ cd ha n lt, turnedBelow_at μ cd hb n lt]
  exact Prod.ext (Prod.ext rfl (congrArg (fun xs => anth xs p) eq.1)) eq.2

/-- The countdown runs from n to one. The pointer is a word even if
    the base and count are arbitrary natural numbers. -/
def address (base k n r : Nat) :=
  Op.eval .add [base, Op.eval .mul [k, Op.eval .sub [n,r]]]

theorem address_eq (base k n r : Nat) (h : r ≤ n) :
    address base k n r = (base + k * (n-r)) % W := by
  simp only [address, Op.eval, show n+W-r = n-r+W by omega, Nat.add_mod_right,
    Nat.mul_mod_mod, Nat.add_mod_mod]

/-- Replace an invariant base slot by a pointer. Only the accumulator
    escapes. The generated equations check both complete open turns. -/
theorem stride (hd : CtxOk ir t.dst)
    (hx : renamed t i = some (.loop j c ws [] (.word 0)))
    (hy : get t.dst (t.atN i) = some (.loop j c vs [] (.word 0)))
    (ha : bodyAt bs j = some a) (hb : bodyAt ds j = some b) (lt : j < n)
    (s : List Nat → Nat → Nat → Nat → St)
    (head : ∀ xs h p z, nth (s xs h p z).words 0 = h)
    (init : ∀ L env, let xs := (stateAt μ cd L env ir ws []).words
      let z := den μ cd L env ir c
      stateAt μ cd L env ir ws [] = s xs (nth xs 0) (nth xs 1) z ∧
      stateAt μ cd L env ir vs [] = s xs (nth xs 0) (Op.eval .add [nth xs 1,0]) z)
    (step : ∀ A B xs h p z r,
      let old := s xs h p z
      let ptr := address p k z r
      let y := nth (advance μ cd A a r old).words 0
      turn μ cd A a r old = .go (s xs y p z) ∧
      turn μ cd B b r (s xs h ptr z) = .go (s xs y (Op.eval .add [ptr,k]) z)) :
    Span μ cd (loopsBelow μ cd bs n) (loopsBelow μ cd ds n) ir t i (i+1) := by
  apply site hx
  intro env
  let D := loopsBelow μ cd ds n
  let A := loopsBelow μ cd bs j
  let B := loopsBelow μ cd ds j
  let xs := (stateAt μ cd D env ir ws []).words
  let p := nth xs 1
  let z := den μ cd D env ir c
  have go (r : Nat) (le : r ≤ z) (h : Nat) :
      let old := turns μ cd A a r (s xs h p z)
      let new := turns μ cd B b r (s xs h (address p k z r) z)
      nth new.words 0 = nth old.words 0 ∧ new.failure = old.failure := by
    induction r generalizing h with
    | zero => simp only [turns, Ended.words, Ended.failure, head, and_self]
    | succ r ih =>
      have inc : Op.eval .add [address p k z (r+1),k] = address p k z r := by
        rw [address_eq _ _ _ _ le, address_eq _ _ _ _ (by omega)]
        simp only [Op.eval, Nat.mod_add_mod]
        rw [show z-r = z-(r+1)+1 by omega, Nat.mul_succ, Nat.add_assoc]
      dsimp only
      have eq := step A B xs h p z (r+1)
      dsimp only at eq
      rw [turns_go _ _ _ _ _ _ _ eq.2, turns_go _ _ _ _ _ _ _ eq.1, inc]
      exact ih (by omega) _
  have start : address p k z z = Op.eval .add [p,0] := by
    simp only [address_eq _ _ _ _ (Nat.le_refl z), Nat.sub_self, Nat.mul_zero, Op.eval]
  have eq := go z (Nat.le_refl _) (nth xs 0)
  dsimp only at eq
  rw [start] at eq
  rw [expose hd hy]
  simp only [result, evalNode, failureAt, outOf, turnedBelow_at μ cd ha n lt, turnedBelow_at μ cd hb n lt]
  have e := init D env
  dsimp only [stateAt, D] at e
  refine (congrArg (fun st => (outOf μ (turns μ cd B b z st) (.word 0), (turns μ cd B b z st).failure)) e.2).trans <|
    Eq.trans ?_
      (congrArg (fun st => (outOf μ (turns μ cd A a z st) (.word 0), (turns μ cd A a z st).failure)) e.1.symm)
  exact Prod.ext (Prod.ext eq.1 rfl) eq.2

/- Abstract the expensive operations while comparing two open turns.
    In particular, conversion need never evaluate a shift, a large modulus
    or a store into a symbolic array. Specialize only after conversion. -/
namespace Fast
structure Ops where
  op : Op → List Nat → Nat
  read : List Nat → Nat → Nat
  write : List Nat → Nat → Nat → List Nat
def real : Ops := ⟨Op.eval,nth,setAt⟩
def node (f : Ops) (m : Nat) (cd : Call) (L : Loops) (e : Env) (v : List Nat) (a : List (List Nat)) : Node → Nat × List Nat
  | .op o xs => (f.op o (xs.map (nth v)),[])
  | .aget x i => (f.read (anth a x) (nth v i),[])
  | .aset x i y => (0, f.write (anth a x) (nth v i) (nth v y))
  | n => evalNode m cd L e v a n
def run (f : Ops) (m : Nat) (cd : Call) (L : Loops) (e : Env) : List Node → List Nat → List (List Nat) → List Nat × List (List Nat)
  | [], v, a => (v,a)
  | n::ns, v, a =>
    let p := node f m cd L e v a n
    run f m cd L e ns (v ++ [p.1]) (a ++ [p.2])
def st (f : Ops) (m : Nat) (cd : Call) (L : Loops) (e : Env) (g : List Node) (w a : List Nat) :=
  let p := run f m cd L e g [] []
  stOf p.1 p.2 w a
def next (f : Ops) (m : Nat) (cd : Call) (L : Loops) (b : Body) (x : Nat) (s : St) :=
  st f m cd L (loopEnv b.next.length s x) b.nodes b.next b.anext

def step (f : Ops) (m : Nat) (cd : Call) (L : Loops) (b : Body) (x : Nat) (s : St) :=
  if b.requires.isEmpty && b.stop.isNone then Step.go (next f m cd L b x s)
  else turn m cd L b x s

def block (f : Ops) (m : Nat) (cd : Call) (L : Loops) (b : Body) (r k : Nat) (s : St) : Nat → St
  | 0 => s
  | d+1 => next f m cd L b (f.op .sub [f.op .mul [r,k],d]) (block f m cd L b r k s d)

def output (f : Ops) (m : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (i : Nat) :=
  let v := run f m cd L env g [] []
  ((nth v.1 i, anth v.2 i), (nodeAt g i).bind (failureAt L v.1 v.2))

theorem runReal (m cd L env g v ar) :
    run real m cd L env g v ar = evalFrom m cd L env g v ar := by
  induction g generalizing v ar with
  | nil => rfl
  | cons x xs ih =>
    have eq : node real m cd L env v ar x = evalNode m cd L env v ar x := by cases x <;> rfl
    simp only [run, evalFrom, eq, ih]

theorem stReal (m cd L env g w ar) :
    st real m cd L env g w ar = stateAt m cd L env g w ar := by
  simp only [st, runReal, stateAt, eval]

theorem nextReal (m cd L b x s) :
    next real m cd L b x s = advance m cd L b x s := stReal ..

theorem stepReal (m cd L b x s) :
    step real m cd L b x s = turn m cd L b x s := by
  unfold step
  split
  · rename_i h
    simp at h
    simp only [nextReal, advance, stateAt, turn, h.1, h.2, firstFailure, stOf]
  · rfl

theorem blockReal (m cd L b r k s d) :
    block real m cd L b r k s d = group m cd L b (r*k) s d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [block, group, ih, nextReal]; rfl

theorem outputReal (m cd L env g i) :
    output real m cd L env g i = atNode m cd L env g i := by
  simp only [output, runReal, atNode, den, aden, eval]

end Fast

end Adder.Kernel.Simplify
/-- info: 'Adder.Kernel.Simplify.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.Simplify.sound
