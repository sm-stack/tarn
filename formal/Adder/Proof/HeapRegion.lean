/- Open a length-prefixed allocation over the reserved tail. In contrast
to newOk the payload is allowed to be dirty before the call. -/
import Adder.Proof.Reserve
import Adder.Proof.Rewrite

namespace Adder.Kernel.WordCopy

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
/-- A successful strict bound on the exponent certifies the size of
    a power-of-two allocation, including the largest shift of 31. -/
def extentPow (c : Ctx) (n test : Nat) : Bool :=
  match c.node n, c.node test with
  | some (.op .shl [e,one]), some (.op .lt [a,b]) =>
    match c.node b with
    | some (.num k) => decide (a = e ∧ e < n ∧ one < n ∧ a < test ∧ b < test ∧
        c.node one = some (.num 1) ∧ k ≤ 32)
    | _ => false
  | _,_ => false

theorem extentPow_ok (hc : CtxOk g c) {n test : Nat}
    (ok : extentPow c n test = true) (pass : Chosen (den μ cd L env g test) true) :
    den μ cd L env g n < 2^32 := by
  unfold extentPow at ok
  split at ok <;> try contradiction
  rename_i e one a b hn ht
  split at ok <;> try contradiction
  rename_i k hb
  obtain ⟨rfl,he,ho,ha,hl,h1,hk⟩ := of_decide_eq_true ok
  have testEq := den_op μ cd L env g (ctx_node hc ht) ⟨ha,hl,trivial⟩
  simp only [List.map,Op.eval,den_num μ cd L env g (ctx_node hc hb)] at testEq
  have pos : den μ cd L env g test ≠ 0 := pass
  have lt : den μ cd L env g a < k := by
    if h : den μ cd L env g a < k then exact h else
      rw [testEq,ite_eq_right h] at pos
      exact (pos rfl).elim
  rw [den_op μ cd L env g (ctx_node hc hn) ⟨he,ho,trivial⟩]
  simp only [List.map,Op.eval,den_num μ cd L env g (ctx_node hc h1),
    ite_eq_left (show den μ cd L env g a < 256 by omega),Nat.one_mul]
  have bound : 2 ^ den μ cd L env g a ≤ 2^31 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) bound) (by decide)


/-- A checked bit mask can also bound a heap allocation. -/
theorem fits32 (hc : CtxOk g c) {x : Nat}
    (ok : Simplify.fits c x 0 (2^32-1) = true) :
    den μ cd L env g x < 2^32 := by
  have hv : Simplify.Values c none (den μ cd L env g) :=
    Simplify.values (t := ⟨c,c,.nil⟩) hc (fun _ e => nomatch e)
  have ht := Simplify.fits_ok hv ok
  simp only [Simplify.clip, Nat.shiftRight_zero] at ht
  have le : den μ cd L env g x &&& (2^32-1) ≤ 2^32-1 := Nat.and_le_right
  rw [ht] at le
  omega

/-- The header doubles as the first seed of a forward, overlapping copy. -/
def seedCode : List Instr :=
  [.dup 3,.mstore,.dup 2,.push 32,.add,.dup 3,.dup 3,.push 5,.shl]

def fillCheck (c : Ctx) (pc entry finish : Nat) : Bool :=
  decide (Rom.trace c seedCode pc = some (pc+11) ∧ sharedCopy c (pc+11) entry = true ∧
    Rom.trace c [.swap 2,.mstore] (pc+11+8) = some finish)

private theorem repeatMove (n p v : Nat) (m : Memory) (seed : loadWord m p = v) (hv : v < W)
    (i : Nat) (hi : i < n) : loadWord (move n p (p+32) m) (p+32+32*i) = v := by
  induction n generalizing p m i with
  | zero => omega
  | succ n ih =>
    rw [move,seed]
    have h : loadWord (storeWord m (p+32) v) (p+32) = v := by
      rw [loadWord_store_same,Nat.mod_eq_of_lt hv]
    cases i with
    | zero =>
      refine Eq.trans (loadWord_congr ?_) h
      intro j hj
      exact outside _ _ _ _ (.inl (by omega))
    | succ i =>
      rw [show p+32+32*(i+1) = p+32+32+32*i by omega]
      exact ih _ _ h i (by omega)

private theorem fillBack (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {pc q finish : Nat} (site : fillCheck c pc q finish = true)
    (p n v : Nat) (hv : v < W) (st : List Nat) (m : Memory) (room : p+32*(n+1) < W)
    (k : ∀ u : Memory, (∀ i, i < p ∨ 2*W ≤ i → u i = m i) →
      (∀ i, i < n → loadWord u (p+32+32*i) = v) → Q ⟨finish,(p+32)::st,u⟩) :
    Q ⟨pc,v::n::p::st,m⟩ := by
  obtain ⟨h,ok,tail⟩ := of_decide_eq_true site
  let a := storeWord m p v
  have start : Rom.Block cd c.code seedCode (v::n::p::st) m
      (32*n::p::(p+32)::n::p::st) a :=
    .cons (t := p::v::n::p::st) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::p::st) (n := a) (fun _ _ => rfl) <|
    .cons (t := p::n::p::st) (n := a) (fun _ _ => rfl) <|
    .cons (t := 32::p::n::p::st) (n := a) (fun _ _ => rfl) <|
    .cons (t := (p+32)::n::p::st) (n := a) (fun _ _ => by
      simp only [execI,Nat.add_comm 32 p,Nat.mod_eq_of_lt (show p+32 < W by omega)]) <|
    .cons (t := p::(p+32)::n::p::st) (n := a) (fun _ _ => rfl) <|
    .cons (t := n::p::(p+32)::n::p::st) (n := a) (fun _ _ => rfl) <|
    .cons (t := 5::n::p::(p+32)::n::p::st) (n := a) (fun _ _ => rfl) <|
    .cons (fun _ _ => by
      simp only [execI,ite_eq_left (by decide : 5 < 256),show 2^5 = 32 by decide,Nat.mul_comm n 32,
        Nat.mod_eq_of_lt (show 32*n < W by omega)]) .nil
  let b := move n p (p+32) a
  have stop : Rom.Block cd c.code [.swap 2,.mstore] ((p+32)::n::p::st) b
      ((p+32)::st) (storeWord b p n) :=
    .cons (t := p::n::(p+32)::st) (n := b) (fun _ _ => rfl) <| .cons (fun _ _ => rfl) .nil
  apply start.back hc hq h
  apply sharedBack hc hq ok n p (p+32) (n::p::st) a (by omega) (by omega)
  apply stop.back hc hq tail
  apply k
  · intro i hi
    unfold b a; rw [storeWord_out _ _ _ (by omega),outside _ _ _ _ (by omega),storeWord_out _ _ _ (by omega)]
  · intro i hi
    refine Eq.trans (loadWord_congr ?_) (repeatMove n p v a (by
      unfold a; rw [loadWord_store_same,Nat.mod_eq_of_lt hv]) hv i hi)
    intro j hj
    exact storeWord_out _ _ _ (by omega)

def args (ts : List Tag) (seed : Option Nat) :=
  if seed.isSome then ts.drop 1 else ts

def initOk (μ : Nat) (c : Ctx) (s : CState) (z finish : Nat) : Option Nat → Bool
  | none => isNum c z 0 && decide (Rom.trace c reserveCode s.pc = some finish)
  | some entry => exactIs μ c (s.tags.headD .any) z && fillCheck c s.pc entry finish

private theorem initBack [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {s : CState} {z finish seed} (ok : initOk μ c s z finish seed = true)
    (short : c.code.length < W) {a b ts} (et : args s.tags seed = a::b::ts)
    {stack : List Nat} {m : Memory} (hs : Rel (TagOk μ cd L env g) s.tags stack)
    (k : ∀ l p st, TagOk μ cd L env g a l → TagOk μ cd L env g b p →
      Rel (TagOk μ cd L env g) ts st → p+32*(l+1) < W ∧
      (∀ u : Memory, (∀ i, i < p ∨ 2*W ≤ i → u i = m i) →
       (∀ i, i < l → loadWord u (p+32+32*i) = den μ cd L env g z) → Q ⟨finish,(p+32)::st,u⟩)) :
    Q ⟨s.pc,stack,m⟩ := by
  cases seed with
  | none =>
    change s.tags = _ at et
    rw [et] at hs
    simp only [initOk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases stack with _|⟨l,_|⟨p,st⟩⟩ <;> simp only [Rel,and_false] at hs
    obtain ⟨room,post⟩ := k l p st hs.1 hs.2.1 hs.2.2
    apply (reserveBlock (cd := cd) c.code m st p l room).back hc hq ok.2
    apply post _ (fun _ hi => reserveOutside _ _ _ _ _ (by omega))
    intro i hi
    rw [isNum_sound hc ok.1]
    apply loadWord_zero
    intro q hq
    simp only [reserve,copyCode,ite_eq_left (show p+32 ≤ p+32+32*i+q ∧
      p+32+32*i+q < p+32+32*l by constructor <;> omega),getD_of_ge c.code (i := W-1+(p+32+32*i+q-(p+32))) (by omega),Nat.zero_mod]
  | some entry =>
    cases h : s.tags with
    | nil => simp [args,h] at et
    | cons x xs =>
      simp only [args,h,Option.isSome_some,ite_true,List.drop_succ_cons,List.drop_zero] at et
      subst xs
      rw [h] at hs
      simp only [initOk,h,List.headD_cons,Bool.and_eq_true] at ok
      rcases stack with _|⟨v,_|⟨l,_|⟨p,st⟩⟩⟩ <;> simp only [Rel,and_false] at hs
      obtain ⟨hv,hw⟩ := exactIs_sound hc hs.1 ok.1
      obtain ⟨room,post⟩ := k l p st hs.2.1 hs.2.2.1 hs.2.2.2
      subst v
      exact fillBack hc hq ok.2 p l _ hw st m room post

/-- Heap layouts give an empty literal a header too. Require a checked
    zero node for its size, so no nonempty literal can use this path. -/
def allocationAt (c : Ctx) (r n : Nat) : Option Node :=
  match c.node r with
  | some (.alit []) => if isNum c n 0 then some (.anew n n) else none
  | other => other

private theorem allocationAt_ok (hc : CtxOk g c) {r n z}
    (ok : allocationAt c r n = some (.anew n z)) (lt : n < r) (lt' : z < r) :
    aden μ cd L env g r = List.replicate (den μ cd L env g n) (den μ cd L env g z) := by
  unfold allocationAt at ok
  split at ok
  · rename_i e
    split at ok
    · rename_i hz
      rw [aden_alit μ cd L env g (ctx_node hc e),isNum_sound hc hz]
      rfl
    · contradiction
  · exact aden_anew μ cd L env g (ctx_node hc ok) lt lt'

/-- The header occupies region j, the payload j+1. Only the latter
    gives permission to read array elements. -/
def openOk (μ : Nat) (c : Ctx) (j lo r n : Nat) (s u : CState) (seed : Option Nat := none) : Bool :=
  match args s.tags seed, allocationAt c r n with
  | a::b::ts, some (.anew k z) =>
    decide (k = n ∧ n < r ∧ z < r ∧ initOk μ c s z u.pc seed = true ∧
      exactIs μ c a n = true ∧ Slice.scratch s.mem b j lo = true ∧
      u.tags = .addr (j+1) :: ts ∧
      u.mem = ⟨.region (j+1) lo,0,.arr r,0⟩ :: s.mem)
  | _, _ => false

theorem open_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r n s u seed} (h : openOk μ c j lo r n s u seed = true)
    (short : c.code.length < W) (fit : Fit env (j+1) lo)
    (header : env.cap j = 1) (cap : env.cap (j+1) = den μ cd L env g n)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold openOk at h
  split at h
  · rename_i a b ts len z et en
    obtain ⟨rfl,lt,lt',init,ex,scratch,ut,um⟩ := of_decide_eq_true h
    apply initBack hc hq init short et hs
    intro l p st ha hb hs
    obtain ⟨hl,_⟩ := exactIs_sound hc ha ex
    have ptr : p = env.base j := by
      have hd := scratch
      unfold Slice.scratch at hd
      split at hd
      · rename_i hj
        subst j
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        have : b = .lit lo := hd.2
        subst b
        rw [fit.base0]
        exact hb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        have : b = .addr j := hd.2.1
        subst b
        exact hb.1
    have payload : env.base (j+1) = p+32 := by rw [fit.adj,header,ptr,Nat.mul_one]
    have size : env.cap (j+1) = l := cap.trans hl.symm
    have room := fit.fitsW
    rw [payload,size] at room
    have endLt : p + 32*(l+1) < W := by omega
    refine ⟨endLt,?_⟩
    intro u' pre filled
    apply k
    obtain ⟨hw',hr'⟩ := Slice.memory hr hw hb scratch (m := u') pre
    rw [AState,StateOk,ut,um]
    refine ⟨⟨rfl,⟨⟨payload.symm,by omega⟩,hs⟩, memOk_region hw' (fun _ _ => rfl)⟩, ?_⟩
    refine ⟨fun i d t found => ?_,fun w i d hw hp => ?_,fun F hf => ?_⟩
    · simp only [regionAt] at found
      cases e : Nat.beq (j+1) i with
      | false => rw [e] at found; exact hr'.content _ _ _ found
      | true =>
        simp only [e,cond,Nat.zero_le,ite_true] at found
        cases found
        rw [← Nat.eq_of_beq_eq_true e]
        intro cell hh
        cases hh
        simp only [Cell.read,allocationAt_ok (μ := μ) (cd := cd) (L := L) (env := env) hc en lt lt',
          ← hl,List.length_replicate,size,payload]
        refine ⟨trivial,fun i hi => ?_⟩
        rw [nth_replicate _ _ _ hi]
        exact filled i hi
    · rcases List.mem_cons.mp hw with rfl | hw
      · cases hp; exact fit
      · exact hr'.fit w i d hw hp
    · exact hr'.fresh F (fun w hw => hf w (.tail _ hw))
  · cases h

/-- A new pair of regions fits given a sealed predecessor and the checked
    payload bound. No condition on bytes beyond the cursor is required. -/
theorem open_checked [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r n s u seed} (h : openOk μ c j lo r n s u seed = true)
    (short : c.code.length < W) (few : j+1 < 2^64)
    (base : env.base 0 = lo) (adj : ∀ k, env.base (k+1) = env.base k + 32*env.cap k)
    (header : env.cap j = 1) (cap : env.cap (j+1) = den μ cd L env g n)
    (small : den μ cd L env g n < 2^32)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  refine open_to hc hq h short ?_ header cap hm k
  unfold openOk at h
  split at h
  · have hs := (of_decide_eq_true h).2.2.2.2.2.1
    simp only [Slice.scratch,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨hlo,hi,_⟩ := hs.1.1
    refine ⟨hlo,base,adj,few,by rwa [cap],?_⟩
    rw [adj j,header,cap]
    split at hs
    · rename_i hz
      subst j
      omega
    · rename_i hz
      simp only [Bool.and_eq_true,hasRegion,List.any_eq_true] at hs
      obtain ⟨w,hw,eq⟩ := hs.2.2
      split at eq
      · rename_i i d hp
        have hf := (hm.2.fit w i d hw hp).fits
        have he := Nat.eq_of_beq_eq_true eq
        have ha := adj i
        rw [show i+1=j by omega] at ha hf
        omega
      · cases eq
  · cases h

/-- When CSE reuses a literal or an index expression, the current
    payload (possibly a loop result) is the authority on its extent. -/
def capacitySlot (μ : Nat) (c : Ctx) (j n a : Nat) (out orig : Tag) : Bool :=
  if out = orig then true else
    match out,orig with
    | .len b,t => decide (a = b) && exactIs μ c t n
    | .is x,.len b => decide (x = n ∧ b = a)
    | .is x,t => decide (c.node x = some (.alen a) ∧ a < x) && exactIs μ c t n
    | .addr i,.entry k x =>
      decide (k = j ∧ i = j+1 ∧ (x = n ∨ (c.node x = some (.alen a) ∧ a < x)))
    | _,_ => false

def capacityOk (μ : Nat) (c : Ctx) (j n a : Nat) (s t : CState) : Bool :=
  decide (s.pc = t.pc ∧ s.mem = t.mem) && holdsLen c s.mem j a &&
    all2 (capacitySlot μ c j n a) t.tags s.tags

theorem capacity_ok [Modulus μ] (hc : CtxOk g c) {j n a s t m}
    (ok : capacityOk μ c j n a s t = true)
    (cap : env.cap j = den μ cd L env g n)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [capacityOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hp,hr⟩,len⟩,ht⟩ := ok
  obtain ⟨size,lo,fit⟩ := holdsLen_sound hc hm.2 len
  have lim : env.cap j < W := Nat.lt_trans fit.small (by decide)
  obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
  refine ⟨⟨mp.trans hp, all2_rel ?_ _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  intro f o v check hv
  unfold capacitySlot at check
  split at check
  · subst f; exact hv
  split at check
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨rfl,he⟩ := check
    obtain ⟨e,h⟩ := exactIs_sound hc hv he
    exact ⟨e.trans (size.trans cap).symm,h⟩
  · obtain ⟨rfl,rfl⟩ := of_decide_eq_true check
    exact ⟨hv.1.trans (size.trans cap),hv.2⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨node,lt⟩,he⟩ := check
    obtain ⟨e,h⟩ := exactIs_sound hc hv he
    exact ⟨by rw [den_alen μ cd L env g (ctx_node hc node) lt,size,Nat.mod_eq_of_lt lim,cap,e],h⟩
  · obtain ⟨rfl,rfl,rfl | ⟨node,lt⟩⟩ := of_decide_eq_true check
    · simp only [TagOk,← cap,Nat.mod_eq_of_lt fit.fitsW] at hv
      exact ⟨by rw [fit.adj,hv],hv ▸ fit.fitsW⟩
    simp only [TagOk,den_alen μ cd L env g (ctx_node hc node) lt,size,Nat.mod_eq_of_lt lim,
      Nat.mod_eq_of_lt fit.fitsW] at hv
    exact ⟨by rw [fit.adj,hv],hv ▸ fit.fitsW⟩
  · cases check

/-- Two observations in the same environment can name different versions
    of a region. Only the capacity is transported, never the contents. -/
def indexAlias (c : Ctx) (x y : Nat) (f a : Tag) : Bool :=
  match f,a with
  | .entry i n,.entry j k =>
    decide (i = j ∧ c.node k = some (.alen x) ∧ c.node n = some (.alen y) ∧ x < k ∧ y < n)
  | _,_ => false

private theorem indexAlias_ok (hc : CtxOk g c) {x y f a v}
    (eq : (aden μ cd L env g x).length = (aden μ cd L env g y).length)
    (h : indexAlias c x y f a = true) (hv : TagOk μ cd L env g a v) :
    TagOk μ cd L env g f v := by
  unfold indexAlias at h
  split at h <;> try contradiction
  obtain ⟨rfl,hk,hn,lt,lt'⟩ := of_decide_eq_true h
  simp only [TagOk,den_alen μ cd L env g (ctx_node hc hk) lt,
    den_alen μ cd L env g (ctx_node hc hn) lt',eq] at hv ⊢
  exact hv

def rebindTag (c : Ctx) (x y : Nat) (f a : Tag) := decide (f = a ∨ (a = .len x ∧ f = .len y) ∨ (a = .size x ∧ f = .size y) ∨ indexAlias c x y f a = true)

/-- At a snapshot allocation the two capacities agree. This equality
    survives changes of contents and the loop's environment extension. -/
def snapshotCap (c : Ctx) (s : CState) (r n a : Nat) :=
  decide (c.node n = some (.alen a) ∧ a < n) && holdsLen c s.mem r a

theorem snapshotCap_ok (hc : CtxOk g c) {s r n a m j}
    (ok : snapshotCap c s r n a = true)
    (cap : env.cap j = den μ cd L env g n)
    (hm : AState μ cd L env g s m) : env.cap j = env.cap r := by
  simp only [snapshotCap,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hn,lt⟩,ha⟩ := ok
  obtain ⟨len,_,fit⟩ := holdsLen_sound hc hm.2 ha
  rw [cap,den_alen μ cd L env g (ctx_node hc hn) lt,len,
    Nat.mod_eq_of_lt (Nat.lt_trans fit.small (by decide : 2^32 < W))]

/-- Two live descriptors can name separate copies of a single logical
    array. Only their lengths agree after either copy is written. -/
def twinCaps (c : Ctx) (s : CState) (r k a : Nat) :=
  holdsLen c s.mem r a && holdsLen c s.mem k a

theorem twinCaps_ok [Modulus μ] (hc : CtxOk g c) {s r k a m}
    (ok : twinCaps c s r k a = true) (h : AState μ cd L env g s m) :
    env.cap r = env.cap k := by
  obtain ⟨hr,hk⟩ := Bool.and_eq_true_iff.mp ok
  exact (holdsLen_sound hc h.2 hr).1.symm.trans (holdsLen_sound hc h.2 hk).1

def equalCap (c : Ctx) (r k x y : Nat) (s t : CState) :=
  holdsLen c s.mem r x && holdsLen c s.mem k y && decide (s.pc = t.pc ∧ s.mem = t.mem) &&
    all2 (rebindTag c x y) t.tags s.tags

theorem equalCap_ok [Modulus μ] (hc : CtxOk g c) {s t r k x y m}
    (ok : equalCap c r k x y s t = true)
    (cap : env.cap r = env.cap k)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [equalCap,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,hp,hr⟩,ht⟩ := ok
  have eq := (holdsLen_sound hc hm.2 hx).1.trans
    (cap.trans (holdsLen_sound hc hm.2 hy).1.symm)
  obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
  refine ⟨⟨mp.trans hp, all2_rel ?_ _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  intro f o v check hv
  rcases of_decide_eq_true check with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hi
  · exact hv
  · exact ⟨hv.1.trans eq,hv.2⟩
  · simp only [TagOk,eq] at hv ⊢; exact hv
  · exact indexAlias_ok hc eq hi hv

def historyOk (c : Ctx) (r x y : Nat) (before after s t : CState) : Bool :=
  ((holdsLen c before.mem r x && holdsLen c after.mem r y) ||
    (holdsLen c before.mem r y && holdsLen c after.mem r x)) &&
    (if s.mem = t.mem then decide (s.pc = t.pc) && all2 (rebindTag c x y) t.tags s.tags
     else stateView (rebindTag c x y) (fun a b => decide (a = b)) t s)

def rebindOk (c : Ctx) (r x y : Nat) (before s t : CState) := historyOk c r x y before s s t

/-- Follow a snapshot length back to its source, even when both arrays
    have acquired new names at loop exits. Check both capacities before
    removing the word reduction in the source length. -/
def copiedLenOk (c : Ctx) (j k n x y : Nat) (fromState before s t : CState) : Bool :=
  holdsLen c fromState.mem j x && holdsLen c before.mem k y &&
    decide (c.node n = some (.alen y) ∧ y < n ∧ s.pc = t.pc ∧ s.mem = t.mem) &&
    all2 (rebindTag c x y) t.tags s.tags

theorem copiedLen_ok [Modulus μ] (hc : CtxOk g c) {j k n x y fromState before s t m₁ m₀ m}
    (ok : copiedLenOk c j k n x y fromState before s t = true)
    (hf : AState μ cd L env g fromState m₁)
    (hb : AState μ cd L env g before m₀)
    (cap : env.cap j = den μ cd L env g n)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [copiedLenOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,hn,lt,hp,hr⟩,ht⟩ := ok
  obtain ⟨sy,_,fit⟩ := holdsLen_sound hc hb.2 hy
  have eq := (holdsLen_sound hc hf.2 hx).1.trans cap
  rw [den_alen μ cd L env g (ctx_node hc hn) lt, sy,
    Nat.mod_eq_of_lt (Nat.lt_trans fit.small (by decide : 2^32 < W)), ← sy] at eq
  obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
  refine ⟨⟨mp.trans hp, all2_rel ?_ _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  intro f o v check hv
  rcases of_decide_eq_true check with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hi
  · exact hv
  · exact ⟨hv.1.trans eq,hv.2⟩
  · simp only [TagOk,eq] at hv ⊢; exact hv
  · exact indexAlias_ok hc eq hi hv

/-- Saved observations survive new local allocations if the logical
    inputs and the observed capacity still agree. -/
theorem historyAcross_ok [Modulus μ] (hc : CtxOk g c) {E F : Env} {r x y before after s t m₀ m₁ m}
    (ok : historyOk c r x y before after s t = true)
    (hb : AState μ cd L E g before m₀)
    (ha : AState μ cd L F g after m₁)
    (hm : AState μ cd L env g s m) (be : E = withRegs E env) (af : F = withRegs F env)
    (same : E.cap r = F.cap r) : AState μ cd L env g t m := by
  simp only [historyOk,Bool.and_eq_true] at ok
  obtain ⟨either,ok⟩ := ok
  have past {e : Env} {u p i} (he : e = withRegs e env)
      (h : AState μ cd L e g u p) (ha : holdsLen c u.mem r i = true) :
      (aden μ cd L env g i).length = e.cap r := by
    rw [← aden_regs μ cd L e env g i, ← he]
    exact (holdsLen_sound hc h.2 ha).1
  have eq : (aden μ cd L env g x).length = (aden μ cd L env g y).length := by
    rcases Bool.or_eq_true_iff.mp either with e | e <;> obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp e
    · exact (past be hb hx).trans (same.trans (past af ha hy).symm)
    · exact (past af ha hy).trans (same.symm.trans (past be hb hx).symm)
  have rel : ∀ f o v, rebindTag c x y f o = true → TagOk μ cd L env g o v → TagOk μ cd L env g f v := by
    intro f o v check hv
    rcases of_decide_eq_true check with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hi
    · exact hv
    · exact ⟨hv.1.trans eq,hv.2⟩
    · simp only [TagOk,eq] at hv ⊢; exact hv
    · exact indexAlias_ok hc eq hi hv
  split at ok
  · rename_i hr
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
    exact ⟨⟨mp.trans (of_decide_eq_true hp), all2_rel rel _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  · exact state_view rfl rfl rfl rel (fun _ _ h => congrArg _ (of_decide_eq_true h)) ok hm

theorem history_ok [Modulus μ] (hc : CtxOk g c) {r x y before after s t m₀ m₁ m}
    (ok : historyOk c r x y before after s t = true)
    (hb : AState μ cd L env g before m₀)
    (ha : AState μ cd L env g after m₁)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  exact historyAcross_ok hc ok hb ha hm rfl rfl rfl

theorem rebind_ok [Modulus μ] (hc : CtxOk g c) {r x y before s t m₀ m}
    (ok : rebindOk c r x y before s t = true)
    (hb : AState μ cd L env g before m₀)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  exact history_ok hc ok hb hm hm

/-- The optimizer can use the scaled length of an allocation as the
    offset of an unrelated access. Check the node before discarding the
    word reduction. This requires no continued ownership of that array. -/
def entryOk (c : Ctx) (s t : CState) : Bool :=
  match s.tags,t.tags with
  | .entry j x :: xs,.entry k y :: ys =>
    match c.node x with
    | some (.alen a) =>
      let r := aroot c (a+1) a
      match c.node r with
      | some (.anew n z) =>
        decide (j = k ∧ n = y ∧ n < r ∧ z < r ∧ a < x ∧ xs = ys ∧ s.pc = t.pc ∧ s.mem = t.mem)
      | _ => false
    | _ => false
  | _,_ => false

theorem entry_ok (hc : CtxOk g c) {s t m}
    (ok : entryOk c s t = true)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  unfold entryOk at ok
  split at ok
  · rename_i j x xs k y ys hs ht
    split at ok
    · rename_i a ha
      dsimp only at ok
      split at ok
      · rename_i n z hn
        obtain ⟨rfl,rfl,lt,lz,la,rfl,hp,hr⟩ := of_decide_eq_true ok
        obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
        refine ⟨⟨mp.trans hp, ?_, hr ▸ mm⟩, hr ▸ mr⟩
        rw [hs] at ms
        rw [ht]
        cases h : m.stack with
        | nil => simp [h,Rel] at ms
        | cons v vs =>
          simp only [h,Rel,TagOk] at ms ⊢
          rw [den_alen μ cd L env g (ctx_node hc ha) la, ← aroot_len hc (a+1) a,
              aden_anew _ _ _ _ _ (ctx_node hc hn) lt lz,List.length_replicate,
              Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod] at ms
          exact ms
      · cases ok
    · cases ok
  · cases ok

/-- Only pointers into the retained prefix, including its end cursor,
    have the same interpretation after replacing the capacity tail. -/
def prefixTag (j : Nat) : Tag → Bool
  | .addr i | .entry i _ | .guarded i .. => decide (i ≤ j)
  | _ => true

def prefixOk (j lo : Nat) (s : CState) : Bool :=
  s.tags.all (prefixTag j) && s.mem.all (fun w => Slice.before j lo w && prefixTag j w.tag)

/-- Logical bounds depend only on the values of the registers. Opening
    or retiring scratch changes the region layout but leaves these fixed. -/
theorem boundsAt {e : Env} {ρ : Nat → Nat} {bs : List Bound}
    (h : BoundsHold μ cd L e g ρ bs) (hw : env.word = e.word) (ha : env.arr = e.arr) :
    BoundsHold μ cd L env g ρ bs := by
  have same : env = withRegs env e := by simp only [withRegs, ← hw, ← ha]
  have eq : Qty.val μ cd L env g ρ = Qty.val μ cd L e g ρ := by
    funext q
    rw [same]
    cases q <;> simp only [Qty.val, den_regs, aden_regs]
  intro b hb
  have ok := h b hb
  cases b with
  | le l r => simp only [Bound.Holds, eq]; exact ok
  | sign x nz => rw [same]; simp only [Bound.Holds, den_regs]; exact ok

abbrev layoutOf {s m} (_ : AState μ cd L env g s m) : Env := env

abbrev entryLayout {s m} (_ : AState μ cd L env g s m) : Env :=
  { env with kept := savedWords s m, saved := capture (aden μ cd L env g) env.saved }

/-- The new header is always present, even for an empty payload. -/
def extend (e : Env) (j lo size : Nat) : Env :=
  let cap := fun i => if i < j then e.cap i else if i = j then 1 else if i = j+1 then size else 0
  {e with base := layBase lo cap, cap := cap}

private theorem retained {j lo size : Nat} (base : env.base 0 = lo)
    (adj : ∀ i, env.base (i+1) = env.base i + 32 * env.cap i) :
    ∀ i, i ≤ j → (extend env j lo size).base i = env.base i
  | 0, _ => base.symm
  | i+1, hi => by
    change (extend env j lo size).base i + 32 * (extend env j lo size).cap i = _
    rw [adj, retained base adj i (by omega)]
    simp only [extend, ite_eq_left (show i < j by omega)]

private theorem prefix_tag {j : Nat} {E : Env}
    (base : ∀ i, i ≤ j → E.base i = env.base i)
    {t : Tag} {v : Nat} (ht : prefixTag j t = true) (h : TagOk μ cd L env g t v) :
    TagOk μ cd L ({env with base := E.base, cap := E.cap}) g t v := by
  let e := {env with base := E.base, cap := E.cap}
  have d : den μ cd L e g = den μ cd L env g := funext (den_regs μ cd L e env g)
  have a : aden μ cd L e g = aden μ cd L env g := funext (aden_regs μ cd L e env g)
  change TagOk μ cd L e g t v
  cases t <;> simp only [prefixTag,decide_eq_true_eq] at ht <;>
    simp only [TagOk,passes,d,a] at h ⊢ <;> first | exact h | (dsimp only [e]; rw [base _ ht]; exact h)

private theorem resize {j lo s m} (E : Env)
    (hb : ∀ i, i ≤ j → E.base i = env.base i)
    (hc : ∀ i, i < j → E.cap i = env.cap i)
    (adj : ∀ i, E.base (i+1) = E.base i + 32*E.cap i)
    (ok : prefixOk j lo s = true) (hm : AState μ cd L env g s m) :
    AState μ cd L {env with base := E.base, cap := E.cap} g s m := by
  let e := {env with base := E.base, cap := E.cap}
  have hb : ∀ i, i ≤ j → e.base i = env.base i := hb
  have hc : ∀ i, i < j → e.cap i = env.cap i := hc
  simp only [prefixOk,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨⟨pc,stack,mem⟩,regs⟩ := hm
  have hr (w : Seg) (hw : w ∈ s.mem) (i l : Nat) (hp : w.place = .region i l) : i < j :=
    (show i < j ∧ l = lo by simpa [Slice.before,hp] using (ok.2 w hw).1).1
  change AState μ cd L e g s m
  refine ⟨⟨pc,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · suffices ∀ ts vs, (∀ t ∈ ts, prefixTag j t = true) → Rel (TagOk μ cd L env g) ts vs →
        Rel (TagOk μ cd L e g) ts vs from this s.tags m.stack ok.1 stack
    intro ts
    induction ts with
    | nil => intro vs _ h; cases vs <;> exact h
    | cons t ts ih =>
      rintro (_|⟨v,vs⟩) all h
      · exact h
      exact ⟨prefix_tag (E := E) hb (all _ (.head _)) h.1, ih vs (fun u hu => all _ (.tail _ hu)) h.2⟩
  · intro asm _
    obtain ⟨ew,eb⟩ := tags_flat asm s.mem (fun w hw => by
      have hw' := (ok.2 w hw).1
      cases h : w.place <;> simp_all only [Slice.before,Seg.Flat,Bool.false_eq_true])
    obtain ⟨words,bytes⟩ := mem none trivial
    constructor
    · intro o t ho
      rw [ew] at ho
      obtain ⟨w,hw,_,rfl⟩ := wordTag_mem _ _ _ ho
      exact prefix_tag (E := E) hb (ok.2 _ hw).2 (words _ _ ho)
    · intro k t i hk
      rw [eb] at hk
      obtain ⟨w,hw,_,_,_,_,rfl,_⟩ := byteTag_at _ _ _ _ hk
      obtain ⟨v,hv,eq⟩ := bytes _ _ _ hk
      exact ⟨v,prefix_tag (E := E) hb (ok.2 _ hw).2 hv,eq⟩
  · intro i l t h
    obtain ⟨w,hw,hp,_⟩ := regionAt_mem _ _ _ _ _ h
    have hi := hr w hw i l hp
    have ha : aden μ cd L e g = aden μ cd L env g := funext (aden_regs μ cd L e env g)
    unfold RegionHolds
    rw [ha,hb i (Nat.le_of_lt hi),hc i hi]
    exact regs.content i l t h
  · intro w i l hw hp
    have hi := hr w hw i l hp
    have fit := regs.fit w i l hw hp
    refine ⟨fit.lo32,(hb 0 (Nat.zero_le _)).trans fit.base0,adj,fit.few,?_,?_⟩
    · rw [hc i hi]; exact fit.small
    · rw [hb i (Nat.le_of_lt hi),hc i hi]; exact fit.fits
  · intro F hf
    apply regs.fresh F
    intro w hw k hk
    apply hf w hw k
    unfold Seg.covers at hk ⊢
    cases hp : w.place <;> rw [hp] at hk <;> try exact hk
    have hi := hr w hw _ _ hp
    simp only [hb _ (Nat.le_of_lt hi),hc _ hi]
    exact hk

/-- Allocate a private layout for one scope without changing the suspended
    caller's words, memory contents, or promise of freshness. -/
theorem extend_ok {j lo size s m} (base : env.base 0 = lo)
    (adj : ∀ i, env.base (i+1) = env.base i + 32 * env.cap i)
    (ok : prefixOk j lo s = true) (hm : AState μ cd L env g s m) :
    AState μ cd L (extend env j lo size) g s m := by
  let e := extend env j lo size
  have hb : ∀ i, i ≤ j → e.base i = env.base i := retained base adj
  have hc : ∀ i, i < j → e.cap i = env.cap i := fun i hi => by simp only [e,extend,ite_eq_left hi]
  exact resize e hb hc (fun _ => rfl) ok hm

/-- A function returning a fresh array keeps its header and payload
    live. Transport the entire caller state to that extended layout,
    then use the ordinary return rule with the same logical arguments. -/
theorem afterAllocCall {μ : Nat} [Modulus μ] {cd : Call} {bs : List Body} {L : Loops} {env : Env} {g : List Node} {cg c : Ctx}
    (hg : CtxOk g cg) {B : Body} (hc : CtxOk B.nodes c) {f : Nat} {args aargs : List Nat}
    (hL : let st : St := ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩
      L.called f st = .done ⟨B.next.map (den μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes), B.anext.map (aden μ cd (loopsBelow μ cd bs f) (callEnv st) B.nodes)⟩)
    {before last after : CState} {m0 m : Machine}
    (h : abackOk μ cg c f args aargs B.next B.anext before last after (Adder.Kernel.retained bs 12 f B.nodes []) = true)
    {j lo size : Nat} (pre : prefixOk j lo before = true)
    (base : env.base 0 = lo) (adj : ∀ i, env.base (i+1) = env.base i + 32*env.cap i)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd (loopsBelow μ cd bs f) (extend (fenv env ⟨args.map (den μ cd L env g), aargs.map (aden μ cd L env g)⟩ (savedWords before m0, capture (aden μ cd L env g) env.saved)) j lo size)
      B.nodes last m) :
    AState μ cd L (extend env j lo size) g after m := by
  let P := extend env j lo size
  have d : den μ cd L P g = den μ cd L env g := funext (den_regs μ cd L P env g)
  have a : aden μ cd L P g = aden μ cd L env g := funext (aden_regs μ cd L P env g)
  refine abackBorrow_at_done (bs := bs) (env := P) (B := B) hg hc ?_ h
    (extend_ok base adj pre hb) ?_
  · rw [d,a]; exact hL
  · rw [d,a]; exact hm

/-- After a dirty reservation absorbs the dead region, the caller can
    recover its exact layout. No live pointer may refer into the tail. -/
theorem close_local {j lo size s m} (base : env.base 0 = lo)
    (adj : ∀ i, env.base (i+1) = env.base i + 32*env.cap i)
    (ok : prefixOk j lo s = true) (hm : AState μ cd L (extend env j lo size) g s m) :
    AState μ cd L env g s m := by
  exact resize (env := extend env j lo size) env (fun i hi => (retained (j := j) (size := size) base adj i hi).symm)
    (fun i hi => by simp only [extend,ite_eq_left hi]) adj ok hm

def retire (j lo : Nat) (s t : CState) :=
  prefixOk j lo t && stateView (fun a b => decide (a = b)) Nat.beq t s

theorem retire_ok {j lo size s t m} (ok : retire j lo s t = true)
    (hm : AState μ cd L (extend env j lo size) g s m) (base : env.base 0 = lo)
    (adj : ∀ i, env.base (i+1) = env.base i + 32*env.cap i) :
    AState μ cd L env g t m := by
  obtain ⟨pre,view⟩ := Bool.and_eq_true_iff.mp ok
  exact close_local (size := size) base adj pre (state_view rfl rfl rfl
    (by intro f a v eq h; cases of_decide_eq_true eq; exact h)
    (fun a b h => congrArg _ (Nat.eq_of_beq_eq_true h)) view hm)

/-- The size is a denotation in the current turn, independent of
    enclosing capacities. In particular no global cap theorem is used. -/
theorem open_local [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r n s u seed} (h : openOk μ c j lo r n s u seed = true)
    (short : c.code.length < W) (few : j+1 < 2^64)
    (base : env.base 0 = lo) (adj : ∀ i, env.base (i+1) = env.base i + 32*env.cap i)
    (pre : prefixOk j lo s = true)
    (small : den μ cd L env g n < 2^32)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L (extend env j lo (den μ cd L env g n)) g u m' → Q m') : Q m := by
  let e := extend env j lo (den μ cd L env g n)
  have eq : den μ cd L e g n = den μ cd L env g n := den_regs μ cd L e env g n
  refine open_checked (env := e) hc hq h short few rfl (fun _ => rfl) ?_ ?_ ?_
    (extend_ok base adj pre hm) k
  · simp only [e,extend,ite_eq_right (Nat.lt_irrefl j),ite_true]
  · rw [eq]; simp only [e,extend,ite_eq_right (Nat.not_lt.mpr (Nat.le_succ j)),ite_eq_right (Nat.succ_ne_self j),ite_true]
  · rwa [eq]

theorem literalSize_ok (hc : CtxOk g c) {n k : Nat}
    (ok : decide (c.node n = some (.num k) ∧ k < 2^32) = true) : den μ cd L env g n < 2^32 := by
  obtain ⟨node,small⟩ := of_decide_eq_true ok
  rw [den_num μ cd L env g (ctx_node hc node)]
  exact small

end Adder.Kernel.WordCopy

namespace Adder.Kernel.WordCopy
variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

/-- Materialize a conditional descriptor before joining the branches.
    The copy size can come from a third array, provided all three
    capacities agree. Check the actual source against the path facts. -/
def materialize (c : Ctx) (K : List (Nat × Bool)) (r i j k : Nat) (s : CState) : Option CState :=
  match s.tags with
  | .size x :: ts :: td :: rest =>
    match regionAt i s.mem 0, regionAt j s.mem 0 with
    | some (_, .arr u), some (lo, .arr _) =>
      if Snapshot.bulkCheck c s.pc && holdsLen c s.mem k x &&
          decide (i < j ∧ baseOf s.mem ts = some i ∧ baseOf s.mem td = some j ∧
            aunder c K c.nodes u = aunder c K c.nodes r) then
        some ⟨s.pc+3,td::rest,⟨.region j lo,0,.arr r,0⟩::s.mem⟩
      else none
    | _, _ => none
  | _ => none

theorem materialize_to [Modulus μ] {Q : Machine → Prop} (hc : CtxOk g c) (hq : Back cd c.code Q)
    {K : List (Nat × Bool)} {s t : CState} {m : Machine} {r i j k : Nat}
    (ok : materialize c K r i j k s = some t)
    (choice : Known μ cd L env g K)
    (cap : env.cap i = env.cap j) (len : env.cap k = env.cap i)
    (st : AState μ cd L env g s m) (cont : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  rcases s with ⟨pc,tags,ws⟩
  rcases m with ⟨pp,stack,mem⟩
  obtain ⟨⟨rfl,ht,hm⟩,hr⟩ := st
  simp only [materialize] at ok
  split at ok <;> try contradiction
  rename_i x ts td rest
  split at ok <;> try contradiction
  rename_i l u lo v hu hv
  split at ok <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨program,hk⟩,lt,hi,hj,same⟩ := valid
  cases ok
  obtain ⟨bytes,src,sl,rfl,hsize,hsrc,tail⟩ := rel_cons2 ht
  obtain ⟨dst,ss,rfl,hdst,hrest⟩ := rel_cons tail
  obtain ⟨w,hw,hw',_⟩ := regionAt_mem _ _ _ _ _ hu
  obtain ⟨w',hw1,hw2,_⟩ := regionAt_mem _ _ _ _ _ hv
  have fi := hr.fit _ _ _ hw hw'
  have fj := hr.fit _ _ _ hw1 hw2
  have hs := fi.fitsW
  obtain ⟨size,read⟩ := hr.holds _ _ _ hu _ rfl
  have result : aden μ cd L env g r = aden μ cd L env g u := by
    rw [← aunder_sound hc choice c.nodes r, ← same, aunder_sound hc choice]
  have sizeEq : bytes = 32*env.cap i := by
    change bytes = 32 * (aden μ cd L env g _).length % W at hsize
    rw [hsize,(holdsLen_sound hc hr hk).1,len,Nat.mod_eq_of_lt (by omega)]
  have bs := baseOf_sound hr hsrc hi
  have bd := baseOf_sound hr hdst hj
  clear hsize
  subst bytes src dst
  refine Snapshot.bulkBack hc hq program (env.cap i) _ _ _ _ ?_
  let mem' := bulk (env.cap i) (env.base i) (env.base j) mem
  have hr' := region_stored (mem' := mem') hm hr fj
    (fun a h => congrArg (· % 256) (bulk_outside _ _ _ _ (Or.inl (Nat.lt_of_lt_of_le h fj.lo_le))))
    (fun a _ h => bulk_outside _ _ _ _ (by rwa [cap]))
    (show (aden μ cd L env g r).length = env.cap j by rw [result,size,cap])
    (fun a h => by
      rw [← cap] at h
      rw [result, ← read a h, ← Snapshot.readNth mem' _ _ _ h, ← Snapshot.readNth mem _ _ _ h,
        bulk_copied _ _ _ _])
  exact cont _ ⟨⟨rfl,⟨hdst,hrest⟩,hr'.1⟩,hr'.2⟩

/-- A zero-capacity payload and the following cursor have the same
    address. Require the allocation proof at this particular entry. -/
def emptyCursor (r : Nat) (s t : CState) :=
  decide (s.pc = t.pc ∧ s.mem = t.mem) &&
    all2 (fun f a => decide (a = f ∨ (a = Tag.addr r ∧ f = Tag.addr (r+1)))) t.tags s.tags

theorem emptyCursor_ok {r s t m} (ok : emptyCursor r s t = true)
    (empty : env.cap r = 0) (adj : env.base (r+1) = env.base r + 32*env.cap r)
    (st : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [emptyCursor,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,hm⟩,ht⟩ := ok
  obtain ⟨⟨pc,tags,mem⟩,regs⟩ := st
  refine ⟨⟨pc.trans hp, all2_rel ?_ _ _ _ ht tags, hm ▸ mem⟩, hm ▸ regs⟩
  intro f a v chk h
  rcases of_decide_eq_true chk with rfl | ⟨rfl,rfl⟩
  · exact h
  · simp only [TagOk,adj,empty,Nat.mul_zero,Nat.add_zero]; exact h

/-- A tally in an inner loop is bounded by its trip count, even if the
    enclosing loop has already changed the physical layout. -/
theorem tally_le (hc : CtxOk g c) {bs : List Body} {B : Body}
    {n b count j z o t inc x y parent : Nat} {init ainit : List Nat}
    (hb : bodyAt bs b = some B) (earlier : b < parent)
    (hn : countedSizeOk c n b count j z init ainit = true) (ht : tallyOk B j o t inc x y = true) :
    den μ cd (loopsBelow μ cd bs parent) env g n ≤ den μ cd (loopsBelow μ cd bs parent) env g count := by
  simp only [countedSizeOk, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨hl,hc',hz⟩,hi⟩,hai⟩,h0⟩ := hn
  rw [den_aloop μ cd _ env g (ctx_node hc hl) hc' (allBelowB_sound _ hi) (allBelowB_sound _ hai),
    turnedBelow_at μ cd hb parent earlier]
  refine Nat.le_trans (tally_turns μ cd _ ht _ _) ?_
  rw [nth_map _ init j z hz, isNum_sound hc h0, Nat.zero_add]
  exact Nat.le_refl _


theorem tallyBelow (hc : CtxOk g c) {bs : List Body} {B : Body}
    {n b count j z o t inc x y parent : Nat} {init ainit : List Nat}
    (hb : bodyAt bs b = some B) (earlier : b < parent)
    (hn : countedSizeOk c n b count j z init ainit = true) (ht : tallyOk B j o t inc x y = true)
    (small : den μ cd (loopsBelow μ cd bs parent) env g count < 2^32) :
    den μ cd (loopsBelow μ cd bs parent) env g n < 2^32 := by
  exact Nat.lt_of_le_of_lt (tally_le hc hb earlier hn ht) small

/-- A minimum with a small literal is a safe allocation count, even
    when the other operand was computed by wrapping subtraction. -/
def cappedMin (c : Ctx) (e t x y k : Nat) :=
  decide (c.node e = some (.ite t x y) ∧ c.node t = some (.op .lt [x,y]) ∧
    t < e ∧ x < t ∧ y < t ∧ k < 2^32 ∧
    (c.node x = some (.num k) ∨ c.node y = some (.num k)))

theorem min_le_literal (hc : CtxOk g c) {e t x y k : Nat}
    (he : c.node e = some (.ite t x y)) (ht : c.node t = some (.op .lt [x,y]))
    (te : t < e) (xt : x < t) (yt : y < t)
    (literal : c.node x = some (.num k) ∨ c.node y = some (.num k)) :
    den μ cd L env g e ≤ k := by
  rw [den_ite μ cd L env g (ctx_node hc he) te (Nat.lt_trans xt te) (Nat.lt_trans yt te),
    den_op μ cd L env g (ctx_node hc ht) ⟨xt,yt,trivial⟩]
  simp only [List.map,Op.eval]
  have lit : den μ cd L env g x = k ∨ den μ cd L env g y = k :=
    literal.imp (fun h => den_num _ _ _ _ _ (ctx_node hc h)) (fun h => den_num _ _ _ _ _ (ctx_node hc h))
  by_cases h : den μ cd L env g x < den μ cd L env g y <;> simp [h] <;> omega

theorem cappedMin_ok (hc : CtxOk g c) {e t x y k : Nat}
    (ok : cappedMin c e t x y k = true) : den μ cd L env g e < 2^32 := by
  obtain ⟨he,ht,te,xt,yt,hk,literal⟩ := of_decide_eq_true ok
  exact Nat.lt_of_le_of_lt (min_le_literal hc he ht te xt yt literal) hk

/-- Clamping an exponent before a shift is a size certificate in
    itself. No successful prior branch is needed. -/
def cappedPow (c : Ctx) (n e t x y one k : Nat) :=
  decide (c.node n = some (.op .shl [e,one]) ∧ c.node one = some (.num 1) ∧
    c.node e = some (.ite t x y) ∧ c.node t = some (.op .lt [x,y]) ∧
    e < n ∧ one < n ∧ t < e ∧ x < t ∧ y < t ∧ k < 32 ∧
    (c.node x = some (.num k) ∨ c.node y = some (.num k)))

theorem cappedPow_le (hc : CtxOk g c) {n e t x y one k : Nat}
    (ok : cappedPow c n e t x y one k = true) : den μ cd L env g n ≤ 2^k := by
  obtain ⟨hn,h1,he,ht,en,on,te,xt,yt,hk,literal⟩ := of_decide_eq_true ok
  have cap : den μ cd L env g e ≤ k := min_le_literal hc he ht te xt yt literal
  rw [den_op μ cd L env g (ctx_node hc hn) ⟨en,on,trivial⟩]
  simp only [List.map,Op.eval,den_num μ cd L env g (ctx_node hc h1),
    ite_eq_left (show den μ cd L env g e < 256 by omega),Nat.one_mul]
  exact Nat.le_trans (Nat.mod_le _ _) (Nat.pow_le_pow_right (by decide) cap)

theorem cappedPow_ok (hc : CtxOk g c) {n e t x y one k : Nat}
    (ok : cappedPow c n e t x y one k = true) : den μ cd L env g n < 2^32 := by
  have lt := (of_decide_eq_true ok).2.2.2.2.2.2.2.2.2.1
  have le : k ≤ 31 := Nat.le_of_lt_succ lt
  exact Nat.lt_of_le_of_lt (Nat.le_trans (cappedPow_le hc ok)
    (Nat.pow_le_pow_right (by decide) le)) (by decide)

/-- Read the size of an allocation back from its length tag. This
    uses only its graph definition, so it survives retirement. -/
def allocationSlot (c : Ctx) (f a : Tag) : Bool :=
  if f = a then true else
  match f,a with
  | .is n,.len b =>
    let r := aroot c (b+1) b
    match c.node r with
    | some (.anew x z) => decide (n = x ∧ x < r ∧ z < r)
    | _ => false
  | _,_ => false

def allocationView (c : Ctx) (s t : CState) :=
  decide (s.pc = t.pc ∧ s.mem = t.mem) && all2 (allocationSlot c) t.tags s.tags

theorem allocationView_ok [Modulus μ] (hc : CtxOk g c) {s t m}
    (ok : allocationView c s t = true) (st : AState μ cd L env g s m) :
    AState μ cd L env g t m := by
  simp only [allocationView,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hp,hr⟩,ht⟩ := ok
  obtain ⟨⟨mp,ms,mm⟩,mr⟩ := st
  refine ⟨⟨mp.trans hp, all2_rel ?_ _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  intro f a v chk hv
  unfold allocationSlot at chk
  split at chk
  · subst f; exact hv
  split at chk <;> try contradiction
  rename_i n b neq
  dsimp only at chk
  split at chk <;> try contradiction
  rename_i x z hx
  obtain ⟨rfl,lt,lz⟩ := of_decide_eq_true chk
  exact ⟨by rw [hv.1,← aroot_len hc (b+1) b,aden_anew _ _ _ _ _ (ctx_node hc hx) lt lz,
      List.length_replicate],hv.2⟩

/-- A shared LT can serve both a masked memory access and a graph
    predicate. The region establishes that ALen does not wrap. -/
def guardView (c : Ctx) (r x a n p : Nat) (s t : CState) :=
  holdsLen c s.mem r a && decide (c.node n = some (.alen a) ∧ a < n ∧
    c.node p = some (.op .lt [x,n]) ∧ x < p ∧ n < p ∧
    s.tags.head? = some (.inside x a none) ∧ t = {s with tags := .is p :: s.tags.tail})

theorem guardView_ok (hc : CtxOk g c) {s t r x a n p m}
    (ok : guardView c r x a n p s t = true) (st : AState μ cd L env g s m) :
    AState μ cd L env g t m := by
  simp only [guardView,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hr,hn,an,hp,xp,np,head,rfl⟩ := ok
  obtain ⟨len,_,fit⟩ := holdsLen_sound hc st.2 hr
  obtain ⟨⟨pc,tags,mem⟩,regs⟩ := st
  refine ⟨⟨pc, ?_,mem⟩,regs⟩
  change Rel (TagOk μ cd L env g) (.is p :: s.tags.tail) _
  cases hs : s.tags with
  | nil => simp [hs] at head
  | cons u us =>
    simp [hs] at head
    subst u
    rw [hs] at tags
    generalize hv : m.stack = vals at tags ⊢
    cases vals with
    | nil => exact tags.elim
    | cons v vs =>
      simp only [Rel] at tags ⊢
      refine ⟨?_,tags.2⟩
      have h := tags.1
      have small := Nat.lt_trans fit.small (by decide : 2^32 < W)
      simp only [TagOk,passes,Bool.true_and,decide_eq_true_eq,len] at h
      simp only [TagOk,den_op μ cd L env g (ctx_node hc hp) ⟨xp,np,trivial⟩,List.map,Op.eval,
        den_alen μ cd L env g (ctx_node hc hn) an,len,Nat.mod_eq_of_lt small]
      exact ⟨h,by rw [h]; split <;> decide⟩

end Adder.Kernel.WordCopy

namespace Adder.Kernel

/-- Bind the continuation once, before a fork. Each arm must still
    establish the very same checked state at the join. -/
theorem sharedJoin {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node}
    {code : List Nat} {Q : Machine → Prop} {s : CState} {m : Machine}
    (_ : AState μ cd L env g s m) (_ : Back cd code Q) (joined : CState)
    (rest : ∀ t, AState μ cd L env g joined t → Q t)
    (both : (∀ t, AState μ cd L env g joined t → Q t) → Q m) : Q m :=
  both rest

end Adder.Kernel

namespace Adder.Kernel

/-- Bounds are facts about the graph, so they can follow a checked
    state into a temporary heap frame with unchanged registers. -/
theorem BoundsHold.atState {μ : Nat} {cd : Call} {L : Loops} {E F : Env} {g : List Node}
    {ρ : Nat → Nat} {bs : List Bound} {s : CState} {m : Machine}
    (h : BoundsHold μ cd L E g ρ bs) (_ : AState μ cd L F g s m)
    (same : F = withRegs F E) : BoundsHold μ cd L F g ρ bs := by
  have eq : Qty.val μ cd L F g ρ = Qty.val μ cd L E g ρ := by
    conv => lhs; rw [same]
    funext q
    cases q <;> simp only [Qty.val, den_regs, aden_regs]
  intro b hb
  have ok := h b hb
  cases b with
  | le l r => simp only [Bound.Holds, eq]; exact ok
  | sign x nz =>
    simp only [Bound.Holds] at ok ⊢
    rw [same, den_regs]
    exact ok

end Adder.Kernel

namespace Adder.Kernel.WordCopy

/-- Give a whole turn names for its future sizes. No payload becomes
    readable here. Each open still proves its own smallness and checks
    the actual allocation instructions before exposing the new region. -/
theorem planFrame {μ : Nat} {cd : Call} {L : Loops} {E : Env} {g : List Node}
    {j lo n σ r s m} (sizes : List Nat)
    (base : E.base 0 = lo) (adj : ∀ i, E.base (i+1) = E.base i + 32*E.cap i)
    (pre : prefixOk j lo s = true) (st : AState μ cd L (aenv E n σ r) g s m) :
    ∃ F : Env, F.base 0 = lo ∧ (∀ i, F.base (i+1) = F.base i + 32*F.cap i) ∧
      (∀ i, i ≤ j → F.base i = E.base i) ∧ (∀ i, i < j → F.cap i = E.cap i) ∧
      F.kept = E.kept ∧ F.saved = E.saved ∧
      (∀ i x, nth sizes i = x → F.cap (j+2*i) = 1 ∧
        F.cap (j+2*i+1) = den μ cd L (aenv F n σ r) g x) ∧
      AState μ cd L (aenv F n σ r) g s m := by
  let cap := fun i => if i < j then E.cap i else if (i-j)%2 = 0 then 1
    else den μ cd L (loopEnv n σ r) g (nth sizes ((i-j)/2))
  let F := {E with cap := cap, base := layBase lo cap}
  have hc : ∀ i, i < j → F.cap i = E.cap i := fun i hi => ite_eq_left hi
  have hb : ∀ i, i ≤ j → F.base i = E.base i := by
    intro i h
    induction i with
    | zero => exact base.symm
    | succ i ih =>
      change F.base i + 32*F.cap i = _
      rw [adj,ih (by omega),hc i (by omega)]
  refine ⟨F,rfl,fun _ => rfl,hb,hc,rfl,rfl,?_,resize (env := aenv E n σ r) F hb hc (fun _ => rfl) pre st⟩
  intro i x eq
  rw [show den μ cd L (aenv F n σ r) g x = _ from den_regs μ cd L F (loopEnv n σ r) g x]
  simp only [F,cap,ite_eq_right (show ¬ j+2*i < j by omega),ite_eq_right (show ¬ j+2*i+1 < j by omega),
    ite_eq_left (show (j+2*i-j)%2 = 0 by omega),ite_eq_right (show ¬ (j+2*i+1-j)%2 = 0 by omega),
    show (j+2*i+1-j)/2 = i by omega,eq,and_self]

end Adder.Kernel.WordCopy

namespace Adder.Kernel.WordCopy

/-- After moving the heap only literal slots whose values refer to the
    stable prefix may be recovered from the caller's saved words. -/
def parkedPrefix (j : Nat) (before : CState) : Bool :=
  before.mem.all fun w => match w.place with
    | .lit _ => prefixTag j w.tag
    | _ => true

theorem parkedPrefix_ok {μ : Nat} {cd : Call} {L : Loops} {E F : Env} {g : List Node}
    {j before m} (ok : parkedPrefix j before = true)
    (base : ∀ i, i ≤ j → F.base i = E.base i) (st : AState μ cd L E g before m) :
    ∀ off a, lookupWord before.mem off = some a →
      TagOk μ cd L {E with base := F.base, cap := F.cap} g a (loadWord m.mem off) := by
  intro off a h
  apply prefix_tag (E:=F) base _ (mem_lookup _ _ _ _ st.1.2.2 h)
  obtain ⟨w,hw,hp,rfl⟩ := wordTag_mem _ _ _ h
  have tag := List.all_eq_true.mp ok w hw
  simpa only [hp] using tag

end Adder.Kernel.WordCopy

namespace Adder.Kernel.WordCopy

/-- Restore the caller's registers with the heap resulting from the loop.
    The exit certificate checks every recovered stack and memory slot. -/
theorem afterMove {μ : Nat} [Modulus μ] {cd : Call} {L Lb : Loops} {env F : Env}
    {g : List Node} {B : Body} {cg c : Ctx}
    (hg : CtxOk g cg) (hc : CtxOk B.nodes c) {init ainit : List Nat} {b count r' : Nat} {σ' : St}
    (hL : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    (hd : turns μ cd Lb B (den μ cd L env g count) ⟨init.map (den μ cd L env g), ainit.map (aden μ cd L env g)⟩ = .done σ')
    {before done after : CState} {m0 m : Machine} {j : Nat}
    (h : aexitUsing cg c b count init ainit B.next [] before done after = true)
    (ok : parkedPrefix j before = true) (base : ∀ i, i ≤ j → F.base i = env.base i)
    (hk : F.kept = savedWords before m0) (hs : F.saved = capture (aden μ cd L env g) env.saved)
    (hb : AState μ cd L env g before m0)
    (hm : AState μ cd Lb (aenv F B.next.length σ' r') B.nodes done m) :
    AState μ cd L {env with base := F.base, cap := F.cap} g after m := by
  let P := {env with base := F.base, cap := F.cap}
  have d : den μ cd L P g = den μ cd L env g := funext (den_regs μ cd L P env g)
  have a : aden μ cd L P g = aden μ cd L env g := funext (aden_regs μ cd L P env g)
  refine aexitUsing_at (Lb:=Lb) (env:=P) (B:=B) (σ':=σ') (r':=r') hg hc ?_ ?_ h (by intro j x hx; cases j <;> cases hx)
    (fun i _ h => by cases i <;> cases h) (parkedPrefix_ok (F:=F) ok base hb) ?_
  · rw [d,a]; exact hL
  · rw [d,a]; exact hd
  · rw [a,← hk,← hs]
    exact hm

/-- Assign capacities to post-loop allocations without changing the live prefix. -/
theorem future {μ : Nat} {cd : Call} {L : Loops} {E : Env} {g : List Node}
    {j lo s m} (sizes : List Nat)
    (base : E.base 0 = lo) (adj : ∀ i, E.base (i+1) = E.base i + 32*E.cap i)
    (pre : prefixOk j lo s = true) (st : AState μ cd L E g s m) :
    ∃ F : Env, F.base 0 = lo ∧ (∀ i, F.base (i+1) = F.base i + 32*F.cap i) ∧
      (∀ i, i < j → F.cap i = E.cap i) ∧
      (∀ i x, nth sizes i = x → F.cap (j+2*i) = 1 ∧
        F.cap (j+2*i+1) = den μ cd L {E with base := F.base, cap := F.cap} g x) ∧
      AState μ cd L {E with base := F.base, cap := F.cap} g s m := by
  let cap := fun i => if i < j then E.cap i else if (i-j)%2 = 0 then 1
    else den μ cd L E g (nth sizes ((i-j)/2))
  let F := {E with cap := cap, base := layBase lo cap}
  have hc : ∀ i, i < j → F.cap i = E.cap i := fun i hi => ite_eq_left hi
  have hb : ∀ i, i ≤ j → F.base i = E.base i := by
    intro i h
    induction i with
    | zero => exact base.symm
    | succ i ih =>
      change F.base i + 32*F.cap i = _
      rw [adj,ih (by omega),hc i (by omega)]
  refine ⟨F,rfl,fun _ => rfl,hc,?_,resize F hb hc (fun _ => rfl) pre st⟩
  intro i x eq
  let P := {E with base := F.base, cap := F.cap}
  rw [show den μ cd L P g x = _ from den_regs μ cd L P E g x]
  simp only [F,cap,ite_eq_right (show ¬ j+2*i < j by omega),ite_eq_right (show ¬ j+2*i+1 < j by omega),
    ite_eq_left (show (j+2*i-j)%2 = 0 by omega),ite_eq_right (show ¬ (j+2*i+1-j)%2 = 0 by omega),
    show (j+2*i+1-j)/2 = i by omega,eq,and_self]

end Adder.Kernel.WordCopy
