/- A choice of live arrays may change the payload length. Select the
   count before reserving, then select the source with the same test. -/
import Adder.Proof.HeapRegion

namespace Adder.Kernel.ArrayJoin
set_option maxRecDepth 4096
variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

def selectCode : List Instr := [.dup 3,.swap 1,.sub,.swap 1,.iszero,.mul,.add]

private theorem selectBlock (code : List Nat) (m : Nat → Nat) (s : List Nat)
    (p x y : Nat) (hx : x < W) (hy : y < W) :
    Rom.Block cd code selectCode (y::p::x::s) m ((if p = 0 then y else x)::s) m := by
  let d := (y+W-x)%W
  let z := if p = 0 then 1 else 0
  unfold selectCode
  refine .cons (t := x::y::p::x::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := y::x::p::x::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::p::x::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := p::d::x::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := z::d::x::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (z*d%W)::x::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => ?_) .nil
  simp only [execI,z,d]
  split
  · rw [Nat.one_mul,Nat.mod_mod,Nat.add_comm _ x,Nat.add_mod_mod,
       show x+(y+W-x) = y+W by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hy]
  · simp [Nat.mod_eq_of_lt hx]

def count (μ : Nat) (c : Ctx) (r : Nat) (s : CState) : Option CState :=
  match s.tags, c.node r with
  | y::test::x::rest, some (.aite p a b) =>
    if exactIs μ c test p && lenIs μ c x a && lenIs μ c y b &&
        decide (p < r ∧ a < r ∧ b < r ∧ Rom.trace c selectCode s.pc = some (s.pc+7)) then
      some ⟨s.pc+7,.len r::rest,s.mem⟩
    else none
  | _,_ => none

theorem count_to [Modulus μ] {Q : Machine → Prop} (hc : CtxOk g c) (hq : Back cd c.code Q)
    {s t : CState} {m : Machine} {r : Nat} (ok : decide (count μ c r s = some t) = true)
    (st : AState μ cd L env g s m) (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  replace ok := of_decide_eq_true ok
  rcases s with ⟨pc,tags,ws⟩
  rcases m with ⟨pp,stack,mem⟩
  obtain ⟨⟨rfl,ht,hm⟩,hr⟩ := st
  simp only [count] at ok
  split at ok <;> try contradiction
  rename_i ty tc tx rest p a b _ node
  split at ok <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨test,la⟩,lb⟩,hp,ha,hb,trace⟩ := valid
  cases ok
  obtain ⟨y,q,sl,rfl,hy,hq',tail⟩ := rel_cons2 ht
  obtain ⟨x,ss,rfl,hx,hrest⟩ := rel_cons tail
  obtain ⟨ex,bx⟩ := lenIs_sound hc hx la
  obtain ⟨ey,by'⟩ := lenIs_sound hc hy lb
  obtain ⟨rfl,_⟩ := exactIs_sound hc hq' test
  refine (selectBlock (cd := cd) c.code mem ss _ _ _ bx by').back hc hq trace (k _ ⟨⟨rfl,⟨?_,hrest⟩,hm⟩,hr⟩)
  simp only [TagOk,aden_aite _ _ _ _ _ (ctx_node hc node) hp ha hb]
  split <;> exact ⟨by assumption,by assumption⟩

def bounded (c : Ctx) (n r i j : Nat) (s : CState) : Bool :=
  match c.node r with
  | some (.aite p a b) => holdsLen c s.mem i a && holdsLen c s.mem j b &&
      decide (c.node n = some (.alen r) ∧ r < n ∧ p < r ∧ a < r ∧ b < r)
  | _ => false

theorem bounded_ok (hc : CtxOk g c) {n r i j s m}
    (ok : bounded c n r i j s = true) (st : AState μ cd L env g s m) :
    den μ cd L env g n < 2^32 := by
  unfold bounded at ok
  split at ok <;> try contradiction
  rename_i p a b node
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨x,y⟩,len,lt,hp,ha,hb⟩ := ok
  obtain ⟨ex,_,fx⟩ := holdsLen_sound hc st.2 x
  obtain ⟨ey,_,fy⟩ := holdsLen_sound hc st.2 y
  rw [den_alen _ _ _ _ _ (ctx_node hc len) lt, aden_aite _ _ _ _ _ (ctx_node hc node) hp ha hb]
  apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
  split
  · rw [ey]; exact fy.small
  · rw [ex]; exact fx.small

def copyCode := selectCode ++ [.dup 3,.mcopy]

def copy (μ : Nat) (c : Ctx) (r : Nat) (s : CState) : Option CState :=
  match s.tags, c.node r with
  | ty::tc::tx::.size size::td::rest, some (.aite p a b) =>
    match baseOf s.mem tx, baseOf s.mem ty, baseOf s.mem td with
    | some i, some j, some k =>
      match regionAt i s.mem 0, regionAt j s.mem 0, regionAt k s.mem 0 with
      | some (_, .arr u), some (_, .arr v), some (lo, .arr w) =>
        match c.node w with
        | some (.anew n z) =>
          if exactIs μ c tc p && decide (size = r ∧ u = a ∧ v = b ∧ p < r ∧ a < r ∧ b < r ∧
              i < k ∧ j < k ∧ n < w ∧ z < w ∧ r < n ∧ c.node n = some (.alen r) ∧
              Rom.trace c copyCode s.pc = some (s.pc+9)) then
            some ⟨s.pc+9,td::rest,⟨.region k lo,0,.arr r,0⟩::s.mem⟩
          else none
        | _ => none
      | _,_,_ => none
    | _,_,_ => none
  | _,_ => none

theorem copy_to [Modulus μ] {Q : Machine → Prop} (hc : CtxOk g c) (hq : Back cd c.code Q)
    {s t : CState} {m : Machine} {r : Nat} (ok : decide (copy μ c r s = some t) = true)
    (st : AState μ cd L env g s m) (cont : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  replace ok := of_decide_eq_true ok
  rcases s with ⟨pc,tags,ws⟩
  rcases m with ⟨pp,stack,mem⟩
  obtain ⟨⟨rfl,ht,hm⟩,hr⟩ := st
  simp only [copy] at ok
  split at ok <;> try contradiction
  rename_i ty tc tx size td rest p a b node
  split at ok <;> try contradiction
  rename_i i j k hi hj hk
  split at ok <;> try contradiction
  rename_i l u l' v lo w hu hv hw
  split at ok <;> try contradiction
  rename_i n z alloc
  split at ok <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨test,rfl,rfl,rfl,hp,ha,hb,ik,jk,hn,hz,lt,ln,trace⟩ := valid
  cases ok
  obtain ⟨y,q,sl,rfl,hy,hq',tail⟩ := rel_cons2 ht
  obtain ⟨x,bytes,sl',rfl,hx,hsize,tail'⟩ := rel_cons2 tail
  obtain ⟨dst,ss,rfl,hdst,hrest⟩ := rel_cons tail'
  obtain ⟨rfl,_⟩ := exactIs_sound hc hq' test
  have ex := baseOf_sound hr hx hi
  have ey := baseOf_sound hr hy hj
  have ed := baseOf_sound hr hdst hk
  subst x y dst
  obtain ⟨_,f1,f2,_⟩ := regionAt_mem _ _ _ _ _ hu
  obtain ⟨_,g1,g2,_⟩ := regionAt_mem _ _ _ _ _ hv
  obtain ⟨_,k1,k2,_⟩ := regionAt_mem _ _ _ _ _ hw
  have bx := (hr.fit _ _ _ f1 f2).fitsW
  have by' := (hr.fit _ _ _ g1 g2).fitsW
  have fk := hr.fit _ _ _ k1 k2
  have cap := (hr.holds _ _ _ hw _ rfl).1
  rw [aden_anew _ _ _ _ _ (ctx_node hc alloc) hn hz,List.length_replicate,
    den_alen _ _ _ _ _ (ctx_node hc ln) lt] at cap
  have blk := selectBlock (cd := cd) c.code mem (bytes::env.base k::ss)
    (den μ cd L env g p) (env.base i) (env.base j) (by omega) (by omega)
  have res := aden_aite μ cd L env g (ctx_node hc node) hp ha hb
  obtain ⟨idx,low,arr,eq,addr⟩ : ∃ idx low arr, regionAt idx ws 0 = some (low,.arr arr) ∧
      aden μ cd L env g size = aden μ cd L env g arr ∧
      (if den μ cd L env g p = 0 then env.base j else env.base i) = env.base idx := by
    split
    · exact ⟨j,l',v,hv,res.trans (ite_eq_left (by assumption)),rfl⟩
    · exact ⟨i,l,u,hu,res.trans (ite_eq_right (by assumption)),rfl⟩
  obtain ⟨result,base⟩ := addr
  rw [base] at blk
  obtain ⟨len,read⟩ := hr.holds _ _ _ eq _ rfl
  obtain ⟨_,d1,d2,_⟩ := regionAt_mem _ _ _ _ _ eq
  have fit := (hr.fit _ _ _ d1 d2).fitsW
  rw [result,len,Nat.mod_eq_of_lt (by omega)] at cap
  change bytes = 32 * (aden μ cd L env g size).length % W at hsize
  rw [result,len,Nat.mod_eq_of_lt (by omega)] at hsize
  subst bytes
  let mem' := WordCopy.bulk (env.cap idx) (env.base idx) (env.base k) mem
  have move : Rom.Block cd c.code [.dup 3,.mcopy] (env.base idx::32*env.cap idx::env.base k::ss)
      mem (env.base k::ss) mem' :=
    .cons (t := env.base k::env.base idx::32*env.cap idx::env.base k::ss) (n := mem)
      (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)
  refine (blk.append move).back hc hq trace ?_
  have hr' := region_stored (mem' := mem') hm hr fk
    (fun a h => congrArg (· % 256) (WordCopy.bulk_outside _ _ _ _ (Or.inl (Nat.lt_of_lt_of_le h fk.lo_le))))
    (fun a _ h => WordCopy.bulk_outside _ _ _ _ (by rwa [cap]))
    (show (aden μ cd L env g size).length = env.cap k by rw [result,len,cap])
    (fun a h => by
      rw [← cap] at h
      rw [result, ← read a h, ← Snapshot.readNth mem' _ _ _ h, ← Snapshot.readNth mem _ _ _ h,
        WordCopy.bulk_copied _ _ _ _])
  exact cont _ ⟨⟨rfl,⟨hdst,hrest⟩,hr'.1⟩,hr'.2⟩

end Adder.Kernel.ArrayJoin
