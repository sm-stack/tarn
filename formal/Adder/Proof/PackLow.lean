/- Saturated array slices with sub-word elements are packed in scratch.
   Stores overlap, but later stores cannot overwrite a preceding element's
   meaningful bytes. The last store's padding is outside the hash. -/
import Adder.Proof.Columns
import Adder.Proof.Slice

namespace Adder.Kernel.PackLow

abbrev Mem := Nat → Nat

def shift (w : Nat) := 8*(32-w)
def write (m : Mem) (d w x : Nat) := storeWord m d (x * 2^shift w % W)
def pack (w : Nat) : Nat → Nat → Nat → Mem → Mem
  | 0, _, _, m => m
  | n+1, p, d, m => pack w n (p+32) (d+w) (write m d w (loadWord m p))

theorem outside (w n p d : Nat) (m : Mem) {i : Nat}
    (h : i < d ∨ d+w*n+32 ≤ i) : pack w n p d m i = m i := by
  induction n generalizing p d m with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at h
    rw [pack,ih _ _ _ (by omega),write,storeWord_out _ _ _ (by omega)]

private theorem truncate (v : Nat) : bytesOf 32 (v%W) = bytesOf 32 v := by
  have h := bytesOf_beNat (bytesOf 32 v) (bytesOf_lt 32 v)
  rwa [bytesOf_length,beNat_bytesOf, show 256^32=W by decide] at h

theorem low (w d x : Nat) (m : Mem) (hw : w ≤ 32) :
    bytesAt (write m d w x) d w = (wordBytes x).drop (32-w) := by
  rw [← bytesAt_take _ _ hw,bytesAt_word,write,loadWord_store_same,Nat.mod_mod,truncate,wordBytes_eq]
  have part := bytesOf_split w (32-w) (x * 2^shift w)
  rw [show w+(32-w)=32 by omega, Nat.shiftRight_eq_div_pow,
    ← show shift w = 8*(32-w) from rfl,
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide) : 0 < 2^shift w)] at part
  have tail := bytesOf_split (32-w) w x
  rw [Nat.sub_add_cancel hw] at tail
  rw [part,tail,List.take_left' (bytesOf_length _ _),List.drop_left' (bytesOf_length _ _)]

theorem packed (w n p d : Nat) (m : Mem) (hw : w ≤ 32) (room : p+32*n ≤ d) :
    bytesAt (pack w n p d m) d (w*n) =
      (readWords m p n).flatMap (fun x => (wordBytes x).drop (32-w)) := by
  induction n generalizing p d m with
  | zero => simp [bytesAt,readWords]
  | succ n ih =>
    let t := write m d w (loadWord m p)
    have read : readWords t (p+32) n = readWords m (p+32) n :=
      WordCopy.unchanged _ _ (fun k _ hk => storeWord_out _ _ _ (by omega))
    have h : bytesAt (pack w n (p+32) (d+w) t) d w = bytesAt t d w := by
      apply bytesAt_congr
      intro i hi
      rw [outside _ _ _ _ _ (by omega)]
    rw [pack,Nat.mul_succ,Nat.add_comm (w*n),bytesAt_add,h,ih _ _ _ (by omega),read,readWords,List.flatMap_cons]
    exact congrArg (· ++ _) (low w d (loadWord m p) m hw)

def setup (pc : Nat) : List Instr :=
  [.dup 3,.dup 1,.swap 2,.add,.swap 2,.swap 1,.push (pc+26)]
def row (w : Nat) : List Instr :=
  [.jumpdest,.dup 2,.mload,.push (shift w),.shl,.dup 2,.mstore,.push w,.add,.swap 1,.push 32,.add,.swap 1]
def test (pc : Nat) : List Instr :=
  [.jumpdest,.dup 3,.dup 2,.eq,.iszero,.push (pc+10)]

def check (c : Ctx) (pc w : Nat) := decide (
  0 < w ∧ w < 32 ∧ c.dest (pc+10) = true ∧ c.dest (pc+26) = true ∧
  Rom.trace c (setup pc) pc = some (pc+9) ∧ c.instr (pc+9) = some (.jump,1) ∧
  Rom.trace c (row w) (pc+10) = some (pc+26) ∧
  Rom.trace c (test pc) (pc+26) = some (pc+34) ∧ c.instr (pc+34) = some (.jumpi,1) ∧
  Rom.trace c [.pop,.pop,.pop] (pc+35) = some (pc+38))

variable {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}

private theorem body (w p d : Nat) (s : List Nat) (m : Mem) (lo : 0 < w)
    (hs : p+32 < W) (hd : d+w < W) :
    Rom.Block cd c.code (row w) (d::p::s) m ((d+w)::(p+32)::s) (write m d w (loadWord m p)) := by
  let x := loadWord m p
  let v := x * 2^shift w % W
  let t := write m d w x
  have ok : shift w < 256 := by unfold shift; omega
  exact .cons (t := d::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := p::d::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := x::d::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := shift w::x::d::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := v::d::p::s) (n := m) (fun _ _ => by simp only [execI,ite_eq_left ok,v]) <|
    .cons (t := d::v::d::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::p::s) (n := t) (fun _ _ => rfl) <|
    .cons (t := w::d::p::s) (n := t) (fun _ _ => rfl) <|
    .cons (t := (d+w)::p::s) (n := t) (fun _ _ => by simp only [execI,Nat.add_comm w d,Nat.mod_eq_of_lt hd]) <|
    .cons (t := p::(d+w)::s) (n := t) (fun _ _ => rfl) <|
    .cons (t := 32::p::(d+w)::s) (n := t) (fun _ _ => rfl) <|
    .cons (t := (p+32)::(d+w)::s) (n := t) (fun _ _ => by simp only [execI,Nat.add_comm 32 p,Nat.mod_eq_of_lt hs]) <|
    .cons (t := (d+w)::(p+32)::s) (n := t) (fun _ _ => rfl) .nil

private theorem guardBlock (pc p d e : Nat) (s : List Nat) (m : Mem) :
    Rom.Block cd c.code (test pc) (d::p::e::s) m
      ((pc+10)::(if (if d = e then 1 else 0) = 0 then 1 else 0)::d::p::e::s) m := by
  let t := d::p::e::s
  let x := if d = e then 1 else 0
  exact .cons (t := t) (n := m) (fun _ _ => rfl) <|
    .cons (t := e::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := d::e::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := x::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := (if x = 0 then 1 else 0)::t) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil

theorem back (hc : CtxOk g c) (hq : Back cd c.code Q) {pc w : Nat} (ok : check c pc w = true)
    (n p d : Nat) (s : List Nat) (m : Mem) (hs : p+32*n < W) (hd : d+w*n < W)
    (k : Q ⟨pc+38,d::s,pack w n p d m⟩) : Q ⟨pc,w*n::p::d::s,m⟩ := by
  obtain ⟨hw,_,dest,entry,start,jump,writeOk,guardOk,branch,finish⟩ := of_decide_eq_true ok
  have setupOk : Rom.Block cd c.code (setup pc) (w*n::p::d::s) m
      ((pc+26)::d::p::(d+w*n)::d::s) m := by
    let t := d::s
    let b := p::t
    let e := d+w*n
    exact .cons (t := d::w*n::b) (n := m) (fun _ _ => rfl) <|
      .cons (t := d::d::w*n::b) (n := m) (fun _ _ => rfl) <|
      .cons (t := w*n::d::d::b) (n := m) (fun _ _ => rfl) <|
      .cons (t := e::d::b) (n := m) (fun _ _ => by simp only [execI,Nat.add_comm (w*n) d,Nat.mod_eq_of_lt hd,e]) <|
      .cons (t := p::d::e::t) (n := m) (fun _ _ => rfl) <|
      .cons (t := d::p::e::t) (n := m) (fun _ _ => rfl) <|
      .cons (fun _ _ => rfl) .nil
  refine setupOk.back hc hq start ?_
  apply hq _ ⟨pc+26,d::p::(d+w*n)::d::s,m⟩
  · simp only [step,instr_decode hc jump,execI,dest_sound hc entry,ite_true]
  generalize d::s = tail at *
  clear setupOk
  induction n generalizing p d m with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,pack] at k ⊢
    refine (guardBlock pc p d d tail m).back hc hq guardOk ?_
    simp only [ite_true,ite_eq_right (show 1 ≠ (0:Nat) by decide)]
    have pop : Rom.Block cd c.code [.pop,.pop,.pop] (d::p::d::tail) m tail m :=
      .cons (t := p::d::tail) (n := m) (fun _ _ => rfl) <|
      .cons (t := d::tail) (n := m) (fun _ _ => rfl) <|
      .cons (t := tail) (n := m) (fun _ _ => rfl) .nil
    exact hq _ _ (by rw [step,instr_decode hc branch]; rfl) (pop.back hc hq finish k)
  | succ n ih =>
    refine (guardBlock pc p d _ tail m).back hc hq guardOk ?_
    rw [Nat.mul_succ] at hd ⊢
    rw [ite_eq_right (show d ≠ d+(w*n+w) by omega),ite_eq_left rfl]
    have guardJump := (body (cd:=cd) (c:=c) w p d ((d+(w*n+w))::tail) m hw (by omega) (by omega))
    apply hq _ ⟨pc+10,d::p::(d+(w*n+w))::tail,m⟩
    · simp only [step,instr_decode hc branch,execI,dest_sound hc dest,ite_true,ite_eq_right (show 1 ≠ (0:Nat) by decide)]
    apply guardJump.back hc hq writeOk
    rw [show d+(w*n+w)=d+w+w*n by omega]
    exact ih _ _ _ (by omega) (by omega) k


private theorem slice (m : Mem) (p : Nat) (xs : List Nat) (a n : Nat) :
    readWords m p xs.length = xs →
    readWords m (p+32*min a xs.length) (min n (xs.length-a)) = (xs.drop a).take n := by
  induction xs generalizing a n p with
  | nil => simp [readWords]
  | cons x xs ih =>
    intro h
    simp only [List.length_cons,readWords,List.cons.injEq] at h
    cases a with
    | zero =>
      cases n with
      | zero => rfl
      | succ n =>
        rw [List.length_cons,Nat.sub_zero,Nat.zero_min,Nat.mul_zero,Nat.add_zero,Nat.succ_min_succ,readWords,h.1]
        simpa using ih (p+32) 0 n h.2
    | succ a =>
      rw [List.length_cons,Nat.succ_min_succ, Nat.succ_sub_succ_eq_sub,
        show p+32*(min a xs.length+1) = p+32+32*min a xs.length by omega]
      exact ih _ _ _ h.2

def finish : List Instr := [.swap 6,.pop,.swap 1,.swap 5,.keccak]
def packedCheck (tail : List Instr) (bytes : Nat) (c : Ctx) (pc w r a i n : Nat) : Bool :=
  check c pc w && decide (Rom.trace c tail (pc+38) = some (pc+bytes) ∧
    c.node r = some (.hashOf [.arr a i n w]) ∧ a < r ∧ i < r ∧ n < r)

def hashCheck := packedCheck finish 43

/-- The short suffix drops a temporary without rotating saved values. -/
def lightFinish : List Instr := [.swap 2,.pop,.swap 1,.keccak]
def lightCheck := packedCheck lightFinish 42

private theorem packedBack (tail : List Instr) (bytes : Nat) {μ : Nat} {env : Env} {L : Loops}
    (hc : CtxOk g c) (hq : Back cd c.code Q) {pc w r a i n : Nat}
    (ok : packedCheck tail bytes c pc w r a i n = true)
    (p d : Nat) (s : List Nat) (m : Mem) :
    let xs := aden μ cd L env g a
    let start := den μ cd L env g i
    let count := den μ cd L env g n
    let used := min count (xs.length-start)
    let src := p + 32*min start xs.length
    readWords m p xs.length = xs →
    p+32*xs.length ≤ d → d+w*used+32 < W →
    (∀ u : Mem, cd.chain.hash (bytesAt u d (w*used)) % W = den μ cd L env g r →
      Rom.trace c tail (pc+38) = some (pc+bytes) →
      (∀ k, k < d ∨ d+w*used+32 ≤ k → u k = m k) →
      Q ⟨pc+38,d::w*used::s,u⟩) →
    Q ⟨pc,w*used::src::d::w*used::s,m⟩ := by
  intro xs start count used src read apart room cont
  simp only [packedCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ok,last,node,ha,hi,hn⟩ := ok
  have short : w ≤ 32 := Nat.le_of_lt (of_decide_eq_true ok).2.1
  have clear : src + 32*used ≤ d := by unfold src used; omega
  apply back hc hq ok used src d _ m (by omega) (by omega)
  let u := pack w used src d m
  let l := w*used
  have val : cd.chain.hash (bytesAt u d l) % W = den μ cd L env g r := by
    rw [packed _ _ _ _ _ short clear, slice m p xs start count read,
      den_eq μ cd L env g r _ (ctx_node hc node) ⟨⟨ha,hi,hn⟩,trivial⟩]
    simp [evalNode,partBytes,den,aden,xs,start,count]
  exact cont u val last (fun _ h => outside _ _ _ _ _ h)

theorem hashBack {μ : Nat} {env : Env} {L : Loops}
    (hc : CtxOk g c) (hq : Back cd c.code Q) {pc w r a i n : Nat}
    (ok : hashCheck c pc w r a i n = true)
    (p d b x y z t : Nat) (s : List Nat) (m : Mem) :
    let xs := aden μ cd L env g a
    let start := den μ cd L env g i
    let count := den μ cd L env g n
    let used := min count (xs.length-start)
    let src := p + 32*min start xs.length
    readWords m p xs.length = xs →
    p+32*xs.length ≤ d → d+w*used+32 < W →
    (∀ u : Mem, (∀ k, k < d ∨ d+w*used+32 ≤ k → u k = m k) →
      Q ⟨pc+43,den μ cd L env g r::x::y::z::b::s,u⟩) →
    Q ⟨pc,w*used::src::d::w*used::b::x::y::z::t::s,m⟩ := by
  intro xs start count used src read apart room cont
  apply packedBack finish 43 hc hq ok p d _ m read apart room
  intro u val last outsideScratch
  let l := w*used
  have fin : Rom.Block cd c.code finish (d::l::b::x::y::z::t::s) u
      (cd.chain.hash (bytesAt u d l) % W::x::y::z::b::s) u :=
    .cons (t := t::l::b::x::y::z::d::s) (n := u) (fun _ _ => rfl) <|
    .cons (t := l::b::x::y::z::d::s) (n := u) (fun _ _ => rfl) <|
    .cons (t := b::l::x::y::z::d::s) (n := u) (fun _ _ => rfl) <|
    .cons (t := d::l::x::y::z::b::s) (n := u) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  rw [val] at fin
  exact fin.back hc hq last (cont u outsideScratch)


theorem lightBack {μ : Nat} {env : Env} {L : Loops}
    (hc : CtxOk g c) (hq : Back cd c.code Q) {pc w r a i n : Nat}
    (ok : lightCheck c pc w r a i n = true)
    (p d t : Nat) (s : List Nat) (m : Mem) :
    let xs := aden μ cd L env g a
    let start := den μ cd L env g i
    let count := den μ cd L env g n
    let used := min count (xs.length-start)
    let src := p + 32*min start xs.length
    readWords m p xs.length = xs →
    p+32*xs.length ≤ d → d+w*used+32 < W →
    (∀ u : Mem, (∀ k, k < d ∨ d+w*used+32 ≤ k → u k = m k) →
      Q ⟨pc+42,den μ cd L env g r::s,u⟩) →
    Q ⟨pc,w*used::src::d::w*used::t::s,m⟩ := by
  intro xs start count used src read apart room cont
  apply packedBack lightFinish 42 hc hq ok p d _ m read apart room
  intro u val last outsideScratch
  let l := w*used
  have fin : Rom.Block cd c.code lightFinish (d::l::t::s) u
      (cd.chain.hash (bytesAt u d l) % W::s) u :=
    .cons (t := t::l::d::s) (n := u) (fun _ _ => rfl) <|
    .cons (t := l::d::s) (n := u) (fun _ _ => rfl) <|
    .cons (t := d::l::s) (n := u) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  rw [val] at fin
  exact fin.back hc hq last (cont u outsideScratch)

/-- Retain the old tags outside the spill window. Reintroduce the
    parked words only with proofs of their final loads. -/
def frameOk (s u : CState) (ws : List Seg) (ps : List (Nat × Tag)) (cut j lo : Nat) : Bool :=
  viewOk Nat.beq ws s.mem .same (fun _ a b => decide (a = b)) &&
  Slice.scratch ws (.addr j) j lo &&
  ws.all (fun w => match w.place with
    | .lit o => decide (o+32 ≤ cut ∧ o+w.len ≤ cut)
    | _ => true) &&
  decide (u.mem = WordCopy.parked ps ++ ws)

theorem reframe {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node}
    {s u : CState} {ws : List Seg} {ps : List (Nat × Tag)} {cut j lo d : Nat} {m t : Machine}
    (ok : frameOk s u ws ps cut j lo = true)
    (st : AState μ cd L env g s m) (dst : TagOk μ cd L env g (.addr j) d)
    (keep : ∀ k, k < cut ∨ (lo ≤ k ∧ k < d) ∨ 2*W ≤ k → t.mem k = m.mem k)
    (saved : Rel (TagOk μ cd L env g) (ps.map Prod.snd) (ps.map fun p => loadWord t.mem p.1))
    (pc : t.pc = u.pc) (stack : Rel (TagOk μ cd L env g) u.tags t.stack) :
    AState μ cd L env g u t := by
  simp only [frameOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨view,scratch⟩,low⟩,mem⟩ := ok
  obtain ⟨hm,hr⟩ := view_ok (frame := .same) (μ' := μ) (L' := L) (env' := env) (g' := g) rfl rfl
    (fun a b hab => congrArg _ (Nat.eq_of_beq_eq_true hab)) rfl view
    (fun _ _ _ h hv => (of_decide_eq_true h) ▸ hv) st.1.2.2 st.2
  obtain ⟨hm',hr'⟩ := Slice.memoryGap hr hm dst scratch low keep
  have pair := WordCopy.remember (ps:=ps) saved hm' hr'
  rw [← mem] at pair
  exact ⟨⟨pc,stack,pair.1⟩,pair.2⟩

end Adder.Kernel.PackLow
