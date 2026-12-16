/- Copy-on-write for an array with readers of its previous version.
The destination is a separate region allocated at the source length.
No header or fixed scratch slots are needed. -/
import Adder.Surface.WordCopy

namespace Adder.Kernel.Snapshot

variable {μ : Nat} {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}

def setup : List Instr :=
  [.jumpdest,.dup 2,.add,.dup 2,.dup 4,.sub,.swap 1,.swap 2]

def check (c : Ctx) (p : Nat) : Bool :=
  decide (Rom.trace c [.dup 1,.push (p+11)] p = some (p+4)) &&
  decide (c.instr (p+4) = some (.jumpi,1)) &&
  decide (Rom.trace c [.pop,.pop,.push (p+40)] (p+5) = some (p+10)) &&
  decide (c.instr (p+10) = some (.jump,1)) &&
  c.dest (p+11) && decide (Rom.trace c setup (p+11) = some (p+19)) &&
  WordCopy.check c (p+19) && c.dest (p+40) &&
  decide (c.instr (p+40) = some (.jumpdest,1))

theorem back (hc : CtxOk g c) (hq : Back cd c.code Q) {p : Nat} (ok : check c p = true)
    (n src dst : Nat) (s : List Nat) (m : Nat → Nat)
    (hs : src + 32*n < W) (hd : dst + 32*n < W)
    (k : Q ⟨p+41,dst::s,WordCopy.move n src dst m⟩) :
    Q ⟨p,32*n::src::dst::s,m⟩ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨pre,j⟩,short⟩,jmp⟩,go⟩,prep⟩,loop⟩,done⟩,last⟩ := ok
  have endp : Q ⟨p+40,dst::s,WordCopy.move n src dst m⟩ :=
    hq _ _ (by rw [step, instr_decode hc last]; rfl) k
  have start : Rom.Block cd c.code [.dup 1,.push (p+11)] (32*n::src::dst::s) m
      ((p+11)::32*n::32*n::src::dst::s) m :=
    .cons (t := 32*n::32*n::src::dst::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := (p+11)::32*n::32*n::src::dst::s) (n := m) (fun _ _ => rfl) .nil
  refine start.back hc hq pre ?_
  cases n with
  | zero =>
    have skip : Rom.Block cd c.code [.pop,.pop,.push (p+40)] (0::src::dst::s) m
        ((p+40)::dst::s) m :=
      .cons (t := src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := (p+40)::dst::s) (n := m) (fun _ _ => rfl) .nil
    refine hq _ _ (by rw [step,instr_decode hc j]; rfl) (skip.back hc hq short ?_)
    apply hq _ _ _ endp
    simp only [step,instr_decode hc jmp,execI,dest_sound hc done,ite_true,WordCopy.move]
  | succ n =>
    let len := 32*(n+1)
    let limit := (src+len)%W
    let d := (dst+W-src)%W
    have enter : Rom.Block cd c.code setup (len::src::dst::s) m (src::d::limit::dst::s) m :=
      .cons (t := len::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := src::len::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := limit::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := src::limit::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := dst::src::limit::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := d::limit::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := limit::d::src::dst::s) (n := m) (fun _ _ => rfl) <|
      .cons (t := src::d::limit::dst::s) (n := m) (fun _ _ => rfl) .nil
    have shift : (d+src)%W = dst := by
      unfold d
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    apply hq _ _ _ (enter.back hc hq prep ?_)
    · simp only [step,instr_decode hc j,execI,dest_sound hc go,ite_true,
        ite_eq_right (show 32*(n+1) ≠ 0 by omega),len]
    unfold limit len
    rw [Nat.mod_eq_of_lt hs]
    exact WordCopy.back hc hq loop n src dst d _ m hs hd shift endp

theorem readNth (m : Nat → Nat) (n base i : Nat) (h : i < n) :
    nth (readWords m base n) i = loadWord m (base + 32*i) := by
  induction n generalizing i base with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readWords,nth]
    | succ i =>
      rw [readWords,nth,ih (base+32) i (by omega),show base+32+32*i=base+32*(i+1) by omega]

def runWith (trace : Ctx → Nat → Bool) (width : Nat) (c : Ctx) (r : Nat) (s : CState) : Option CState :=
  match s.tags, c.node r with
  | .size x :: ts :: td :: rest, some (.aite p a b) =>
    match baseOf s.mem ts, baseOf s.mem td, c.node b with
    | some i, some j, some (.anew n z) =>
      match regionAt i s.mem 0, regionAt j s.mem 0 with
      | some (_, .arr u), some (lo,.arr v) =>
        if trace c s.pc && isNum c p 1 && decide (i < j ∧ u = a ∧ v = b ∧ sameLen c x a = true ∧
            p < r ∧ a < r ∧ b < r ∧ n < b ∧ z < b ∧ a < n ∧ c.node n = some (.alen a)) then
          some ⟨s.pc+width,td::rest,⟨.region j lo,0,.arr r,0⟩::s.mem⟩
        else none
      | _, _ => none
    | _, _, _ => none
  | _, _ => none

/-- Preserve dst under the three MCOPY operands, including for length zero. -/
def bulkCheck (c : Ctx) (p : Nat) : Bool :=
  decide (Rom.trace c [.swap 1,.dup 3,.mcopy] p = some (p+3))

theorem bulkBack (hc : CtxOk g c) (hq : Back cd c.code Q) {p : Nat} (ok : bulkCheck c p = true)
    (n src dst : Nat) (s : List Nat) (m : Nat → Nat)
    (k : Q ⟨p+3,dst::s,WordCopy.bulk n src dst m⟩) :
    Q ⟨p,32*n::src::dst::s,m⟩ := by
  have blk : Rom.Block cd c.code [.swap 1,.dup 3,.mcopy] (32*n::src::dst::s) m
      (dst::s) (WordCopy.bulk n src dst m) :=
    .cons (t := src::32*n::dst::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := dst::src::32*n::dst::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  exact blk.back hc hq (of_decide_eq_true ok) k

def bulkRun := runWith bulkCheck 3

def run := runWith check 41

/-- Both encodings have to establish the exact return PC, memory and stack. -/
theorem copyWith {move : Nat → Nat → Nat → (Nat → Nat) → Nat → Nat}
    (outside : ∀ n src dst m {k}, k < dst ∨ dst + 32*n ≤ k → move n src dst m k = m k)
    (copied : ∀ n src dst m, src + 32*n ≤ dst → readWords (move n src dst m) dst n = readWords m src n)
    {trace : Ctx → Nat → Bool} {width : Nat}
    (execute : ∀ {p}, trace c p = true → ∀ (n src dst : Nat) (s : List Nat) (m : Nat → Nat),
      src + 32*n < W → dst + 32*n < W →
      Q ⟨p+width,dst::s,move n src dst m⟩ → Q ⟨p,32*n::src::dst::s,m⟩)
    {L : Loops} {env : Env} {s t : CState} {m : Machine} {r : Nat}
    (hc : CtxOk g c) (ok : runWith trace width c r s = some t)
    (st : AState μ cd L env g s m) (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m := by
  rcases s with ⟨pc,tags,ws⟩
  rcases m with ⟨pp,stack,mem⟩
  obtain ⟨⟨rfl,ht,hm⟩,hr⟩ := st
  simp only [runWith] at ok
  split at ok <;> try contradiction
  rename_i x ts td rest p a b htgs hn
  split at ok <;> try contradiction
  rename_i i j n z hi hj hb
  split at ok <;> try contradiction
  rename_i l u lo v hu hv
  split at ok <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨program,num⟩,lt,rfl,rfl,same,hp,ha,hy,hn',hz,hx,he⟩ := valid
  cases ok
  obtain ⟨bytes,src,sl,rfl,hsize,hsrc,tail⟩ := rel_cons2 ht
  obtain ⟨dst,ss,rfl,hdst,hrest⟩ := rel_cons tail
  obtain ⟨w,hw,hw',_⟩ := regionAt_mem _ _ _ _ _ hu
  obtain ⟨w',hw1,hw2,_⟩ := regionAt_mem _ _ _ _ _ hv
  have fi := hr.fit _ _ _ hw hw'
  have fj := hr.fit _ _ _ hw1 hw2
  have hs := fi.fitsW
  obtain ⟨size,read⟩ := hr.holds _ _ _ hu _ rfl
  have cap := (hr.holds _ _ _ hv _ rfl).1
  have small : env.cap i < W := by omega
  rw [aden_anew μ cd L env g (ctx_node hc hb) hn' hz,List.length_replicate,
    den_alen μ cd L env g (ctx_node hc he) hx,size,Nat.mod_eq_of_lt small] at cap
  have result := aden_aite μ cd L env g (ctx_node hc hn) hp ha hy
  rw [isNum_sound hc num,ite_eq_right (by decide)] at result
  have len : bytes = 32*env.cap i := by
    change bytes = 32 * (aden μ cd L env g _).length % W at hsize
    rw [hsize,sameLen_sound hc same,size,Nat.mod_eq_of_lt (by omega)]
  have bs := baseOf_sound hr hsrc hi
  have bd := baseOf_sound hr hdst hj
  clear hsize
  subst bytes src dst
  refine execute program (env.cap i) _ _ _ _ hs (cap.symm ▸ fj.fitsW) ?_
  let mem' := move (env.cap i) (env.base i) (env.base j) mem
  have hr' := region_stored (mem' := mem') hm hr fj
    (fun a h => congrArg (· % 256) (outside _ _ _ _ (Or.inl (Nat.lt_of_lt_of_le h fj.lo_le))))
    (fun a _ h => outside _ _ _ _ (by rwa [cap]))
    (show (aden μ cd L env g r).length = env.cap j by rw [result,size,cap])
    (fun a h => by
      rw [← cap] at h
      rw [result, ← read a h, ← readNth mem' _ _ _ h, ← readNth mem _ _ _ h,
        copied _ _ _ _ (base_apart fi.adj lt)])
  exact k _ ⟨⟨rfl,⟨hdst,hrest⟩,hr'.1⟩,hr'.2⟩

theorem copy_to {L : Loops} {env : Env} {s t : CState} {m : Machine} {r : Nat}
    (hc : CtxOk g c) (hq : Back cd c.code Q) (ok : run c r s = some t)
    (st : AState μ cd L env g s m) (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m :=
  copyWith WordCopy.outside (fun _ _ _ _ h => WordCopy.copied _ _ _ _ (.inr h)) (trace := check) (width := 41) (back hc hq) hc ok st k

theorem bulk_to {L : Loops} {env : Env} {s t : CState} {m : Machine} {r : Nat}
    (hc : CtxOk g c) (hq : Back cd c.code Q) (ok : bulkRun c r s = some t)
    (st : AState μ cd L env g s m) (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m :=
  copyWith WordCopy.bulk_outside (fun _ _ _ _ _ => WordCopy.bulk_copied ..)
    (trace := bulkCheck) (width := 3) (fun h n a b s m _ _ => bulkBack hc hq h n a b s m) hc ok st k

end Adder.Kernel.Snapshot
/-- info: 'Adder.Kernel.Snapshot.copy_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Adder.Kernel.Snapshot.copy_to
