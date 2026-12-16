/- A calldata hash uses scratch beyond every region. No new allocation
   may rely on the previous zero tail once this space is reserved. -/
import Adder.Proof.Rom

namespace Adder.Kernel.Slice
open Rom

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

/-- Oldest segment. It supplies no tags and prevents a subsequent newOk
    from treating scratch as fresh. Both base and total size are words. -/
def reserve : Seg := ⟨.gone 0, 2*W, .any, 0⟩

def sealOk (s u : CState) : Bool :=
  decide (s.pc = u.pc ∧ s.tags = u.tags) && viewOk Nat.beq u.mem s.mem

theorem seal_ok {s u m} (h : sealOk s u = true) (hm : AState μ cd L env g s m) :
    AState μ cd L env g u m := by
  simp only [sealOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  obtain ⟨hw',hr'⟩ := view_ok (frame := .same) (μ' := μ) (L' := L) (env' := env) (g' := g) rfl rfl
    (fun a b hab => congrArg _ (Nat.eq_of_beq_eq_true hab)) rfl h.2 (fun _ f a => literalView_sound f a _) hw hr
  rw [h.1.1] at hp
  rw [h.1.2] at hs
  exact ⟨⟨hp,hs,hw'⟩,hr'⟩

def before (j lo : Nat) (w : Seg) : Bool :=
  match w.place with
  | .lit k => decide (k + 32 ≤ lo ∧ k + w.len ≤ lo)
  | .gone _ => true
  | .region i l => decide (i < j ∧ l = lo)
  | _ => false

def scratch (ws : List Seg) (t : Tag) (j lo : Nat) : Bool :=
  decide (32 ≤ lo ∧ lo < 2^32 ∧ reserve ∈ ws) && ws.all (before j lo) &&
    if j = 0 then decide (t = .lit lo) else decide (t = .addr j) && hasRegion (j-1) ws

theorem location {ws mem t d j lo} (hr : RegsOk μ cd L env g ws mem)
    (ht : TagOk μ cd L env g t d) (h : scratch ws t j lo = true) :
    lo ≤ d ∧ d + 512 < W ∧
    ∀ i l, (∃ w ∈ ws, w.place = .region i l) → env.base i + 32 * env.cap i ≤ d := by
  simp only [scratch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hh : ∀ w ∈ ws, ∀ i l, w.place = .region i l → i < j ∧ l = lo := by
    intro w hw i l hp
    simpa [before,hp] using h.1.2 w hw
  obtain ⟨⟨h32,hlo,_⟩,_⟩ := h.1
  have big : 2^64 * (2:Nat)^64 + 512 < W := by decide
  split at h
  · rename_i hj
    have e : t = .lit lo := of_decide_eq_true h.2
    subst t
    have : d = lo := ht
    refine ⟨by omega, by omega, ?_⟩
    rintro i l ⟨w,hw,hp⟩
    have := hh w hw i l hp
    omega
  · rename_i hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl,hj'⟩ := h.2
    have hd : d = env.base j := ht.1
    simp only [hasRegion, List.any_eq_true] at hj'
    obtain ⟨w,hw,hp⟩ := hj'
    split at hp
    · rename_i k l hk
      have eq := Nat.eq_of_beq_eq_true hp
      have hf := hr.fit w k l hw hk
      have hl := (hh w hw k l hk).2
      have he : d = env.base k + 32 * env.cap k := by rw [hd, show j = k+1 by omega, hf.adj]
      have := hf.lo_le
      have hb := hf.fits
      have := hf.few
      refine ⟨by omega, by omega, ?_⟩
      rintro i l' ⟨v,hv,hv'⟩
      rw [hd]
      exact base_apart hf.adj (hh v hv i l' hv').1
    · cases hp

/-- A packing loop can write both its high scratch and a contiguous
    spill window below the array heap. Forget the overwritten slots
    first, then recover the new ones from actual loads. -/
theorem memoryGap {cut : Nat} {ws mem t d j lo} (hr : RegsOk μ cd L env g ws mem)
    (hm : MemOk μ cd L env g ws mem)
    (ht : TagOk μ cd L env g t d) (h : scratch ws t j lo = true)
    (low : ws.all (fun w => match w.place with
      | .lit o => decide (o+32 ≤ cut ∧ o+w.len ≤ cut)
      | _ => true) = true)
    {m : Nat → Nat} (same : ∀ k, k < cut ∨ (lo ≤ k ∧ k < d) ∨ 2*W ≤ k → m k = mem k) :
    MemOk μ cd L env g ws m ∧ RegsOk μ cd L env g ws m := by
  obtain ⟨hd,_,ha⟩ := location hr ht h
  simp only [scratch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hl : ∀ w ∈ ws, ∀ k, w.place = .lit k → k + 32 ≤ cut ∧ k + w.len ≤ cut := by
    intro w hw k e
    simpa [e] using List.all_eq_true.mp low w hw
  constructor
  · intro asm _
    obtain ⟨ew, eb⟩ := tags_flat asm ws (fun w hw => by
      have := h.1.2 w hw
      cases e : w.place <;> simp_all only [before,Seg.Flat,Bool.false_eq_true])
    obtain ⟨hw,hb⟩ := hm none trivial
    refine ⟨fun o a ho => ?_, fun k a i hk => ?_⟩
    · rw [ew] at ho
      obtain ⟨w,hw',hp,_⟩ := wordTag_mem ws o a ho
      have := hl w hw' o hp
      rw [loadWord_congr (g := mem) (fun i hi => same _ (.inl (by omega)))]
      exact hw o a ho
    · rw [eb] at hk
      obtain ⟨w,hw',o,hp,_,_,_,_⟩ := byteTag_at ws k a i hk
      have := hl w hw' o hp
      rw [same k (.inl (by omega))]
      exact hb k a i hk
  · refine ⟨fun i l a hi b he => ?_,hr.fit,fun F hF k hk => ?_⟩
    · obtain ⟨w,hw,hp,_⟩ := regionAt_mem i ws 0 l a hi
      have := ha i l ⟨w,hw,hp⟩
      have hbase := (hr.fit w i l hw hp).lo_le
      have eq : l = lo := (show i < j ∧ l = lo by simpa [before,hp] using h.1.2 w hw).2
      obtain ⟨hl',hv⟩ := hr.content i l a hi b he
      refine ⟨hl',fun x hx => ?_⟩
      rw [loadWord_congr (g := mem) (fun q hq => same _ (.inr (.inl ⟨by omega, by omega⟩)))]
      exact hv x hx
    · have := hF reserve h.1.1.2.2 (2*W-1) (by change 0 ≤ 2*W-1 ∧ 2*W-1 < 0+2*W; decide)
      rw [same k (.inr (.inr (by omega)))]
      exact hr.fresh F hF k hk

theorem memory {ws mem t d j lo} (hr : RegsOk μ cd L env g ws mem)
    (hm : MemOk μ cd L env g ws mem)
    (ht : TagOk μ cd L env g t d) (h : scratch ws t j lo = true)
    {m : Nat → Nat} (same : ∀ k, k < d ∨ 2*W ≤ k → m k = mem k) :
    MemOk μ cd L env g ws m ∧ RegsOk μ cd L env g ws m := by
  have hd := (location hr ht h).1
  refine memoryGap (cut := lo) hr hm ht h ?_ (fun k hk => same k (by omega))
  simp only [scratch, Bool.and_eq_true, List.all_eq_true] at h
  rw [List.all_eq_true]
  intro w hw
  cases e : w.place <;> try rfl
  simpa only [before,e] using h.1.2 w hw

def bare : List Instr := [.dup 3,.swap 1,.dup 3,.cdcopy,.keccak]
def tagged : List Instr := [.dup 3,.mstore,.dup 3,.swap 1,.dup 3,.push 32,.add,.cdcopy,
  .swap 1,.push 32,.add,.swap 1,.keccak]

theorem copied (cd : Call) (o d n : Nat) (mem : Nat → Nat) :
    bytesAt (copyData cd.data o d n mem) d n = bytesAt cd.data o n := by
  apply bytesAt_congr
  intro i hi
  simp only [copyData, ite_eq_left (show d ≤ d+i ∧ d+i < d+n from ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩), Nat.add_sub_cancel_left, Nat.mod_mod]

theorem bareBlock (cd : Call) (code : List Nat) (o d n : Nat) (s : List Nat) (mem : Nat → Nat) :
    Block cd code bare (o::d::n::s) mem (cd.chain.hash (bytesAt cd.data o n) % W :: s)
      (copyData cd.data o d n mem) := by
  let m := copyData cd.data o d n mem
  exact .cons (t := n::o::d::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := o::n::d::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::o::n::d::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => by simp only [execI,m,copied]) .nil

theorem taggedBlock (cd : Call) (code : List Nat) (p o d n : Nat) (s : List Nat) (mem : Nat → Nat)
    (hd : d+32 < W) (hn : n+32 < W) :
    Block cd code tagged (p::o::d::n::s) mem (cd.chain.hash (wordBytes p ++ bytesAt cd.data o n) % W :: s)
      (copyData cd.data o (d+32) n (storeWord mem d p)) := by
  let m := storeWord mem d p
  let m' := copyData cd.data o (d+32) n m
  have first := bytesAt_list m' (bytesOf 32 p) d (fun i hi => by
    rw [bytesOf_length] at hi
    simp only [m',m,copyData,ite_eq_right (show ¬(d+32 ≤ d+i ∧ d+i < d+32+n) by omega)]
    rw [storeWord_in _ _ _ (by omega) (by omega),Nat.add_sub_cancel_left])
  rw [bytesOf_length] at first
  have hid : (bytesOf 32 p).map (· % 256) = bytesOf 32 p := by
    simpa using List.map_congr_left (l := bytesOf 32 p) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesOf_lt 32 p b hb))
  rw [hid, ← wordBytes_eq] at first
  have second : bytesAt m' (d+32) n = bytesAt cd.data o n := copied ..
  exact .cons (t := d::p::o::d::n::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := o::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::o::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := o::n::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::o::n::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 32::d::o::n::d::n::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (d+32)::o::n::d::n::s) (n := m)
      (fun _ _ => by simp only [execI,Nat.add_comm 32 d,Nat.mod_eq_of_lt hd]) <|
    .cons (t := d::n::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := n::d::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := 32::n::d::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := (32+n)::d::s) (n := m')
      (fun _ _ => by simp only [execI,Nat.mod_eq_of_lt (show 32+n < W by omega)]) <|
    .cons (t := d::(32+n)::s) (n := m') (fun _ _ => rfl) <|
    .cons (fun _ _ => by simp only [execI,bytesAt_add _ 32 n d,first,second]; rfl) .nil

/-- Length certificates for a prefix. A path comparison needs its own
    proof of the taken side, even if the comparison occurs in the graph. -/
def Fits (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (n : Nat) :=
  den μ cd L env g n + 32 < W

theorem literal (hc : CtxOk g c) {n k} (hn : c.node n = some (.num k)) (hk : k+32 < W) :
    Fits μ cd L env g n := by
  unfold Fits
  rwa [den_num μ cd L env g (ctx_node hc hn)]

theorem masked (hc : CtxOk g c) {n a b m k} (hn : c.node n = some (.op .and [a,b]))
    (hm : c.node m = some (.num k)) (h : a < n ∧ b < n ∧ (m = a ∨ m = b) ∧ k+32 < W) :
    Fits μ cd L env g n := by
  obtain ⟨ha,hb,hm',hk⟩ := h
  unfold Fits
  rw [den_op μ cd L env g (ctx_node hc hn) (⟨ha,hb,trivial⟩ : allBelow n [a,b])]
  simp only [List.map,Op.eval]
  rw [← den_num μ cd L env g (ctx_node hc hm)] at hk
  rcases hm' with rfl | rfl
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right Nat.and_le_left _) hk
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right Nat.and_le_right _) hk

theorem checked (hc : CtxOk g c) {x n m k} (hx : c.node x = some (.op .lt [n,m]))
    (hm : c.node m = some (.num k)) (h : n < x ∧ m < x ∧ k+32 ≤ W)
    (ht : Chosen (den μ cd L env g x) true) : Fits μ cd L env g n := by
  have e := den_op μ cd L env g (ctx_node hc hx) (⟨h.1,h.2.1,trivial⟩ : allBelow x [n,m])
  simp only [List.map,Op.eval,den_num μ cd L env g (ctx_node hc hm)] at e
  change den μ cd L env g x ≠ 0 at ht
  unfold Fits
  split at e <;> omega

theorem shifted (hc : CtxOk g c) {n a b k} (hn : c.node n = some (.op .shr [a,b]))
    (hm : c.node a = some (.num k)) (h : a < n ∧ b < n ∧ 0 < k)
    (hb : den μ cd L env g b < W) : Fits μ cd L env g n := by
  unfold Fits
  rw [den_op μ cd L env g (ctx_node hc hn) (⟨h.1,h.2.1,trivial⟩ : allBelow n [a,b])]
  simp only [List.map,Op.eval,den_num μ cd L env g (ctx_node hc hm)]
  have big : 66 < W := by decide
  have hle : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) h.2.2
  have : den μ cd L env g b / 2^k ≤ den μ cd L env g b / 2 := Nat.div_le_div_left hle (by decide)
  split <;> omega

def bareOk (μ : Nat) (c : Ctx) (j lo r o n : Nat) (s u : CState) : Bool :=
  match s.tags with
  | a::b::l::ts => decide (c.node r = some (.hashOf [.data o n]) ∧ o < r ∧ n < r ∧
      exactIs μ c a o = true ∧ exactIs μ c l n = true ∧ scratch s.mem b j lo = true ∧
      trace c bare s.pc = some u.pc ∧ u.tags = .is r :: ts ∧ u.mem = s.mem)
  | _ => false

def taggedOk (μ : Nat) (c : Ctx) (j lo r o n p : Nat) (s u : CState) : Bool :=
  match s.tags with
  | v::a::b::l::ts => decide (c.node r = some (.hashOf [.word p 0 32,.data o n]) ∧
      p < r ∧ o < r ∧ n < r ∧ exactIs μ c v p = true ∧
      exactIs μ c a o = true ∧ exactIs μ c l n = true ∧ scratch s.mem b j lo = true ∧
      trace c tagged s.pc = some u.pc ∧ u.tags = .is r :: ts ∧ u.mem = s.mem)
  | _ => false

theorem bare_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r o n s u} (h : bareOk μ c j lo r o n s u = true)
    {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold bareOk at h
  split at h
  · rename_i a b l ts e
    rw [e] at hs
    rcases st with _|⟨off,_|⟨d,_|⟨len,st⟩⟩⟩ <;> simp only [Rel, and_false] at hs
    obtain ⟨ha,hb,hl,hs⟩ := hs
    obtain ⟨hn,ho,hn',oa,ln,hd,tr,ut,um⟩ := of_decide_eq_true h
    obtain ⟨eo,_⟩ := exactIs_sound hc ha oa
    obtain ⟨en,hw'⟩ := exactIs_sound hc hl ln
    obtain ⟨_,hd',_⟩ := location hr hb hd
    apply (bareBlock cd c.code off d len st mem).back hc hq tr
    apply k
    have he := den_eq μ cd L env g r _ (ctx_node hc hn) ⟨⟨ho,hn'⟩,trivial⟩
    simp [evalNode,partBytes] at he
    obtain ⟨hm',hr'⟩ := memory hr hw hb hd (m := copyData cd.data off d len mem)
      (fun x hx => ite_eq_right (by omega))
    rw [AState,StateOk,ut,um]
    exact ⟨⟨rfl,⟨⟨by rw [he,eo,en]; rfl,Nat.mod_lt _ (by decide)⟩,hs⟩,hm'⟩,hr'⟩
  · cases h

theorem tagged_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {j lo r o n p s u} (h : taggedOk μ c j lo r o n p s u = true)
    (hf : Fits μ cd L env g n) {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨⟨hp,hs,hw⟩,hr⟩ := hm
  rcases m with ⟨pc,st,mem⟩
  dsimp only at hp hs hw hr
  subst pc
  unfold taggedOk at h
  split at h
  · rename_i v a b l ts e
    rw [e] at hs
    rcases st with _|⟨pref,_|⟨off,_|⟨d,_|⟨len,st⟩⟩⟩⟩ <;> simp only [Rel, and_false] at hs
    obtain ⟨hv,ha,hb,hl,hs⟩ := hs
    obtain ⟨hn,hp,ho,hn',vp,oa,ln,hd,tr,ut,um⟩ := of_decide_eq_true h
    obtain ⟨ep,_⟩ := exactIs_sound hc hv vp
    obtain ⟨eo,_⟩ := exactIs_sound hc ha oa
    obtain ⟨en,hw'⟩ := exactIs_sound hc hl ln
    obtain ⟨_,hd',_⟩ := location hr hb hd
    apply (taggedBlock cd c.code pref off d len st mem (by omega) (en ▸ hf)).back hc hq tr
    apply k
    have he := den_eq μ cd L env g r _ (ctx_node hc hn) ⟨hp,⟨ho,hn'⟩,trivial⟩
    have full (x : Nat) : (wordBytes x).take 32 = wordBytes x := by
      rw [wordBytes_eq,List.take_of_length_le (by simp [bytesOf_length])]
    simp [evalNode,partBytes,full] at he
    obtain ⟨hm',hr'⟩ := memory hr hw hb hd (m := copyData cd.data off (d+32) len (storeWord mem d pref))
      (fun x hx => by rw [copyData, ite_eq_right (by omega), storeWord_out _ _ _ (by omega)])
    rw [AState,StateOk,ut,um]
    exact ⟨⟨rfl,⟨⟨by rw [he,ep,eo,en]; rfl,Nat.mod_lt _ (by decide)⟩,hs⟩,hm'⟩,hr'⟩
  · cases h

end Adder.Kernel.Slice
