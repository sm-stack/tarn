/- Open a length-prefixed allocation over the reserved tail. In contrast
to newOk the payload is allowed to be dirty before the call. -/
import Adder.Reserve
import Adder.Rewrite

namespace Adder.Kernel.WordCopy

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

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

/-- The header occupies region j, the payload j+1. Only the latter
    gives permission to read array elements. -/
def openOk (μ : Nat) (c : Ctx) (j lo r n : Nat) (s u : CState) : Bool :=
  match s.tags, c.node r with
  | a::b::ts, some (.anew k z) =>
    decide (k = n ∧ n < r ∧ z < r ∧ isNum c z 0 = true ∧
      exactIs μ c a n = true ∧ Slice.scratch s.mem b j lo = true ∧
      Rom.trace c reserveCode s.pc = some u.pc ∧ u.tags = .addr (j+1) :: ts ∧
      u.mem = ⟨.region (j+1) lo,0,.arr r,0⟩ :: s.mem)
  | _, _ => false

theorem open_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r n s u} (h : openOk μ c j lo r n s u = true)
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
    rw [et] at hs
    rcases st with _|⟨l,_|⟨p,st⟩⟩ <;> simp only [Rel, and_false] at hs
    obtain ⟨ha,hb,hs⟩ := hs
    obtain ⟨rfl,lt,lt',zero,ex,scratch,tr,ut,um⟩ := of_decide_eq_true h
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
    apply (reserveBlock (cd := cd) c.code mem st p l endLt).back hc hq tr
    apply k
    obtain ⟨hw',hr'⟩ := Slice.memory hr hw hb scratch
      (m := reserve c.code mem p l) (fun i hi => reserveOutside _ _ _ _ _ (by omega))
    rw [AState,StateOk,ut,um]
    refine ⟨⟨rfl,⟨⟨payload.symm,by omega⟩,hs⟩, memOk_region hw' (fun _ _ => rfl)⟩, ?_⟩
    refine ⟨fun i d t found => ?_,fun w i d hw hp => ?_,fun F hf => ?_⟩
    · simp only [regionAt] at found
      cases e : Nat.beq (j+1) i with
      | false => rw [e] at found; exact hr'.content _ _ _ found
      | true =>
        simp only [e,cond,Nat.zero_le,if_true] at found
        cases found
        rw [← Nat.eq_of_beq_eq_true e]
        intro cell hh
        cases hh
        simp only [Cell.read,aden_anew μ cd L env g (ctx_node hc en) lt lt',
          isNum_sound hc zero,← hl,List.length_replicate,size,payload]
        refine ⟨trivial,fun i hi => ?_⟩
        rw [nth_replicate _ _ _ hi]
        apply loadWord_zero
        intro q hq
        simp only [reserve,copyCode,if_pos (show p+32 ≤ p+32+32*i+q ∧
          p+32+32*i+q < p+32+32*l by constructor <;> omega),getD_of_ge c.code (i := W-1+(p+32+32*i+q-(p+32))) (by omega),Nat.zero_mod]
    · rcases List.mem_cons.mp hw with rfl | hw
      · cases hp; exact fit
      · exact hr'.fit w i d hw hp
    · exact hr'.fresh F (fun w hw => hf w (.tail _ hw))
  · cases h

/-- A new pair of regions fits given a sealed predecessor and the checked
    payload bound. No condition on bytes beyond the cursor is required. -/
theorem open_checked [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r n s u} (h : openOk μ c j lo r n s u = true)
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
    | .is x,t => decide (c.node x = some (.alen a) ∧ a < x) && exactIs μ c t n
    | .addr i,.entry k x =>
      decide (k = j ∧ i = j+1 ∧ c.node x = some (.alen a) ∧ a < x)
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
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨node,lt⟩,he⟩ := check
    obtain ⟨e,h⟩ := exactIs_sound hc hv he
    exact ⟨by rw [den_alen μ cd L env g (ctx_node hc node) lt,size,Nat.mod_eq_of_lt lim,cap,e],h⟩
  · obtain ⟨rfl,rfl,node,lt⟩ := of_decide_eq_true check
    simp only [TagOk,den_alen μ cd L env g (ctx_node hc node) lt,size,Nat.mod_eq_of_lt lim,
      Nat.mod_eq_of_lt fit.fitsW] at hv
    exact ⟨by rw [fit.adj,hv],hv ▸ fit.fitsW⟩
  · cases check

/-- Two observations in the same environment can name different versions
    of a region. Only the capacity is transported, never the contents. -/
def rebindTag (x y : Nat) (f a : Tag) := decide (f = a ∨ (a = .len x ∧ f = .len y))

def rebindOk (c : Ctx) (r x y : Nat) (before s t : CState) : Bool :=
  holdsLen c before.mem r x && holdsLen c s.mem r y &&
    (if s.mem = t.mem then decide (s.pc = t.pc) && all2 (rebindTag x y) t.tags s.tags
     else stateView (rebindTag x y) (fun a b => decide (a = b)) t s)

/-- Follow a snapshot length back to its source, even when both arrays
    have acquired new names at loop exits. Check both capacities before
    removing the word reduction in the source length. -/
def copiedLenOk (c : Ctx) (j k n x y : Nat) (s t : CState) : Bool :=
  holdsLen c s.mem j x && holdsLen c s.mem k y &&
    decide (c.node n = some (.alen y) ∧ y < n ∧ s.pc = t.pc ∧ s.mem = t.mem) &&
    all2 (rebindTag x y) t.tags s.tags

theorem copiedLen_ok [Modulus μ] (hc : CtxOk g c) {j k n x y s t m}
    (ok : copiedLenOk c j k n x y s t = true)
    (cap : env.cap j = den μ cd L env g n)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [copiedLenOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hx,hy⟩,hn,lt,hp,hr⟩,ht⟩ := ok
  obtain ⟨sy,_,fit⟩ := holdsLen_sound hc hm.2 hy
  have eq := (holdsLen_sound hc hm.2 hx).1.trans cap
  rw [den_alen μ cd L env g (ctx_node hc hn) lt, sy,
    Nat.mod_eq_of_lt (Nat.lt_trans fit.small (by decide : 2^32 < W)), ← sy] at eq
  obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
  refine ⟨⟨mp.trans hp, all2_rel ?_ _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  intro f o v check hv
  rcases of_decide_eq_true check with rfl | ⟨rfl,rfl⟩
  · exact hv
  · exact ⟨hv.1.trans eq,hv.2⟩

theorem rebind_ok [Modulus μ] (hc : CtxOk g c) {r x y before s t m₀ m}
    (ok : rebindOk c r x y before s t = true)
    (hb : AState μ cd L env g before m₀)
    (hm : AState μ cd L env g s m) : AState μ cd L env g t m := by
  simp only [rebindOk,Bool.and_eq_true] at ok
  obtain ⟨⟨hx,hy⟩,ok⟩ := ok
  have eq := (holdsLen_sound hc hb.2 hx).1.trans (holdsLen_sound hc hm.2 hy).1.symm
  have rel : ∀ f o v, rebindTag x y f o = true → TagOk μ cd L env g o v → TagOk μ cd L env g f v := by
    intro f o v check hv
    rcases of_decide_eq_true check with rfl | ⟨rfl,rfl⟩
    · exact hv
    · exact ⟨hv.1.trans eq,hv.2⟩
  split at ok
  · rename_i hr
    obtain ⟨hp,ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨⟨mp,ms,mm⟩,mr⟩ := hm
    exact ⟨⟨mp.trans (of_decide_eq_true hp), all2_rel rel _ _ _ ht ms, hr ▸ mm⟩, hr ▸ mr⟩
  · exact state_view rfl rfl rfl rel (fun _ _ h => congrArg _ (of_decide_eq_true h)) ok hm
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
    simp only [extend, if_pos (show i < j by omega)]

private theorem prefix_tag {j lo size : Nat}
    (base : ∀ i, i ≤ j → (extend env j lo size).base i = env.base i)
    {t : Tag} {v : Nat} (ht : prefixTag j t = true) (h : TagOk μ cd L env g t v) :
    TagOk μ cd L (extend env j lo size) g t v := by
  let e := extend env j lo size
  have d : den μ cd L e g = den μ cd L env g := funext (den_regs μ cd L e env g)
  have a : aden μ cd L e g = aden μ cd L env g := funext (aden_regs μ cd L e env g)
  change TagOk μ cd L e g t v
  cases t <;> simp only [prefixTag,decide_eq_true_eq] at ht <;>
    simp only [TagOk,passes,d,a] at h ⊢ <;> first | exact h | (unfold e; rw [base _ ht]; exact h)

/-- Allocate a private layout for one scope without changing the suspended
    caller's words, memory contents, or promise of freshness. -/
theorem extend_ok {j lo size s m} (base : env.base 0 = lo)
    (adj : ∀ i, env.base (i+1) = env.base i + 32 * env.cap i)
    (ok : prefixOk j lo s = true) (hm : AState μ cd L env g s m) :
    AState μ cd L (extend env j lo size) g s m := by
  let e := extend env j lo size
  have hb : ∀ i, i ≤ j → e.base i = env.base i := retained base adj
  have hc : ∀ i, i < j → e.cap i = env.cap i := fun i hi => by simp only [e,extend,if_pos hi]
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
      exact ⟨prefix_tag hb (all _ (.head _)) h.1, ih vs (fun u hu => all _ (.tail _ hu)) h.2⟩
  · intro asm _
    obtain ⟨ew,eb⟩ := tags_flat asm s.mem (fun w hw => by
      have hw' := (ok.2 w hw).1
      cases h : w.place <;> simp_all only [Slice.before,Seg.Flat,Bool.false_eq_true])
    obtain ⟨words,bytes⟩ := mem none trivial
    constructor
    · intro o t ho
      rw [ew] at ho
      obtain ⟨w,hw,_,rfl⟩ := wordTag_mem _ _ _ ho
      exact prefix_tag hb (ok.2 _ hw).2 (words _ _ ho)
    · intro k t i hk
      rw [eb] at hk
      obtain ⟨w,hw,_,_,_,_,rfl,_⟩ := byteTag_at _ _ _ _ hk
      obtain ⟨v,hv,eq⟩ := bytes _ _ _ hk
      exact ⟨v,prefix_tag hb (ok.2 _ hw).2 hv,eq⟩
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
    refine ⟨fit.lo32,(hb 0 (Nat.zero_le _)).trans fit.base0,fun _ => rfl,fit.few,?_,?_⟩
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

/-- The size is a denotation in the current turn, independent of
    enclosing capacities. In particular no global cap theorem is used. -/
theorem open_local [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r n s u} (h : openOk μ c j lo r n s u = true)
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
  · simp only [e,extend,if_neg (Nat.lt_irrefl j),if_true]
  · rw [eq]; simp only [e,extend,if_neg (Nat.not_lt.mpr (Nat.le_succ j)),if_neg (Nat.succ_ne_self j),if_true]
  · rwa [eq]

end Adder.Kernel.WordCopy
