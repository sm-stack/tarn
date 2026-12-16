/-
A checked exit for heterogeneous ABI routes. The kernel computes
[head words, calldata offset, byte count, head ..., unused slots ...].
The exit copies exactly the requested slice after the live head, clearing
the padding even when scratch memory or trailing calldata is dirty.
-/
import Adder.Proof.CountedReturn

namespace Adder.Kernel.DynamicReturn

open CountedReturn

-- Leave ample room for the header and rounding. The frontend rejects
-- oversized slices before scaling. Even arbitrary descriptors cannot
-- wrap a memory address or expose uninitialized scratch space.
def limit : Nat := 2^248

def payload (cd : Call) (off n : Nat) : List Nat :=
  readWords (fun i => if i < n then cd.data (off+i) else 0) 0 ((n+31)/32)

def encode (cd : Call) : List Nat → List Nat
  | h :: off :: n :: xs => xs.take (count (xs.length+1) h) ++ payload cd off (n % limit)
  | _ => []

def result (cd : Call) : Outcome → Outcome
  | .returns ws => .returns (encode cd ws)
  | x => x

def suffixFor (base sizeAt : Nat) : List Instr :=
  [.mload, .push 1, .push 248, .shl, .push sizeAt, .mload, .mod,
   .push 0, .dup 4, .push base, .add, .dup 3, .add, .mstore,
   .dup 1, .dup 3, .dup 5, .push base, .add, .cdcopy,
   .swap 1, .pop, .push 31, .add, .push 5, .shr, .push 5, .shl, .add, .push base]

def buffer (cd : Call) (m : Nat → Nat) (b off n : Nat) :=
  copyData cd.data off b n (storeWord m (b+n) 0)

theorem blockFor (base sizeAt ptr : Nat) (bounded : base ≤ 224) (cd : Call) (code s : List Nat) (m : Nat → Nat) (h : Nat)
    (small : 32*h < 4*limit) :
    let n := loadWord m sizeAt % limit
    Rom.Block cd code (suffixFor base sizeAt) (ptr::32*h::s) m (base::32*(h+(n+31)/32)::s)
      (buffer cd m (base+32*h) (loadWord m ptr) n) := by
  let a := 32*h
  let b := base+a
  let off := loadWord m ptr
  let n := loadWord m sizeAt % limit
  let k := (n+31)/32
  let t := n::off::a::s
  let p := storeWord m (b+n) 0
  let q := buffer cd m b off n
  have hn : n < limit := Nat.mod_lt _ (by decide)
  have big : 6*limit+256 < W := by decide
  have hb : (base+a)%W = b := Nat.mod_eq_of_lt (by unfold a; omega)
  have he : (n+b)%W = b+n := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by unfold b a; omega)]
  have hr : (31+n)%W = n+31 := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by omega)]
  have hk : (k*32)%W = 32*k := by rw [Nat.mul_comm, Nat.mod_eq_of_lt (by unfold k; omega)]
  have ht : (32*k+a)%W = 32*(h+k) := by
    rw [Nat.mod_eq_of_lt (by unfold k a; omega), Nat.mul_add, Nat.add_comm]
  unfold suffixFor
  refine .cons (t := off::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 1::off::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := 248::1::off::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := limit::off::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := sizeAt::limit::off::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := loadWord m sizeAt::limit::off::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := t) (n := m) (fun _ _ => rfl) <|
    .cons (t := 0::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := a::0::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := base::a::0::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := b::0::t) (n := m) (fun _ _ => by simp only [execI,hb]) <|
    .cons (t := n::b::0::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := (b+n)::0::t) (n := m) (fun _ _ => by simp only [execI,he]) <|
    .cons (t := t) (n := p) (fun _ _ => rfl) <|
    .cons (t := n::t) (n := p) (fun _ _ => rfl) <|
    .cons (t := off::n::t) (n := p) (fun _ _ => rfl) <|
    .cons (t := a::off::n::t) (n := p) (fun _ _ => rfl) <|
    .cons (t := base::a::off::n::t) (n := p) (fun _ _ => rfl) <|
    .cons (t := b::off::n::t) (n := p) (fun _ _ => by simp only [execI,hb]) <|
    .cons (t := t) (n := q) (fun _ _ => rfl) <|
    .cons (t := off::n::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := n::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 31::n::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := (n+31)::a::s) (n := q) (fun _ _ => by simp only [execI,hr]) <|
    .cons (t := 5::(n+31)::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := k::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 5::k::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 32*k::a::s) (n := q) (fun _ _ => by simp only [execI,ite_eq_left (by decide : 5 < 256),show 2^5 = 32 by decide,hk]) <|
    .cons (t := 32*(h+k)::s) (n := q) (fun _ _ => by simp only [execI,ht]) <|
    .cons (fun _ _ => rfl) .nil


abbrev suffix := suffixFor 96 64

theorem words_eq {m p : Nat → Nat} (k o d : Nat)
    (same : ∀ i, i < 32*k → m (o+i) % 256 = p (d+i) % 256) :
    readWords m o k = readWords p d k := by
  induction k generalizing o d with
  | zero => rfl
  | succ k ih =>
    rw [readWords, readWords, loadWord, loadWord, bytesAt_congr 32 o d
      (g := p) (fun i hi => same i (by omega)), ih (o+32) (d+32)]
    intro i hi
    rw [Nat.add_assoc, Nat.add_assoc]
    exact same _ (by omega)

theorem split_words (m : Nat → Nat) (o h k : Nat) :
    readWords m o (h+k) = readWords m o h ++ readWords m (o+32*h) k := by
  induction h generalizing o with
  | zero => simp [readWords]
  | succ h ih =>
    rw [Nat.succ_add, readWords, ih, readWords,
      show o+32*(h+1) = o+32+32*h by omega, List.cons_append]

theorem contentsFor (base : Nat) (cd : Call) (m : Nat → Nat) (h off n : Nat) :
    readWords (buffer cd m (base+32*h) off n) base (h+(n+31)/32) =
      readWords m base h ++ payload cd off n := by
  rw [split_words]
  congr 1
  · apply words_eq
    intro i hi
    rw [buffer, copyData, ite_eq_right (by omega), storeWord, ite_eq_right (by omega)]
  · apply words_eq
    intro i hi
    let b := base+32*h
    by_cases lt : i < n
    · simp [buffer,copyData,lt]
    have z : (bytesOf 32 0).getD (b+i-(b+n)) 0 = 0 :=
      getD_loadWord (fun _ => 0) 0 (by omega)
    change buffer cd m b off n (b+i) % 256 = _
    rw [buffer,copyData,ite_eq_right (by omega),storeWord,ite_eq_left ⟨by omega,by omega⟩,z]
    simp [lt]

def check (μ : Nat) (c : Ctx) (s : CState) : Bool :=
  let slots := c.outs.length - 3
  decide (3 ≤ c.outs.length ∧ 32*(slots+1) < limit) &&
    checkOuts μ c s.mem 0 c.outs &&
    match Rom.trace c (program (slots+1) ++ suffix) s.pc with
    | some pc => c.instr pc == some (.ret,1)
    | none => false

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
  {m : Machine} {s : CState}

theorem length_words (m : Nat → Nat) (o n : Nat) : (readWords m o n).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [readWords,ih]

theorem sound [Modulus μ] (hc : CtxOk g c) (ok : check μ c s = true)
    (hm : StateOk μ cd L env g s m) :
    Reaches cd c.code m (result cd (.returns (c.outs.map (den μ cd L env g)))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨size,fit⟩,outs⟩,trace⟩ := ok
  split at trace
  · rename_i last ht
    have ret := eq_of_beq trace
    have read := checkOuts_sound hc hm.2.2 c.outs 0 outs
    let slots := c.outs.length - 3
    let h := count (slots+1) (loadWord m.mem 0)
    have le : h ≤ slots := by unfold h count; split <;> omega
    change 32*(slots+1) < limit at fit
    have big : limit < W := by decide
    rw [← read, show c.outs.length = slots+3 by unfold slots; omega]
    change Reaches cd c.code m (.returns (encode cd (loadWord m.mem 0 :: loadWord m.mem 32 ::
      loadWord m.mem 64 :: readWords m.mem 96 slots)))
    rw [encode, length_words, takeWords _ _ _ _ le]
    rw [← hm.1] at ht
    apply Rom.Block.back hc (back_reaches cd c.code _)
      ((setup cd _ m.stack m.mem _ (Nat.lt_trans fit big)).append
        (blockFor 96 64 32 (by decide) cd _ _ _ h (by omega))) ht
    apply reaches_done
    simp only [step, instr_decode hc ret, execI, Nat.mul_mod_right, ite_true,
      Nat.mul_div_cancel_left _ (by decide : 0 < 32), contentsFor]
  · cases trace

theorem last_held [Modulus μ] (hc : CtxOk g c) (ok : check μ c s = true)
    (hm : StateOk μ cd L env g s m) {reqs} (hr : Held μ cd L env g reqs) :
    Reaches cd c.code m (result cd (outcomeOf μ cd L env g c.outs (upReqs reqs))) := by
  rw [outcomeOf_held hr]
  exact sound hc ok hm

theorem last_asked [Modulus μ] (hc : CtxOk g c) (ok : check μ c s = true)
    (hm : StateOk μ cd L env g s m) {reqs} (hr : Asked μ cd L env g reqs) :
    Reaches cd c.code m (result cd (outcomeOf μ cd L env g c.outs reqs)) := by
  rw [outcomeOf_asked hr]
  exact sound hc ok hm

theorem refused {reqs data outs} (hf : Refused μ cd L env g reqs data) :
    result cd (outcomeOf μ cd L env g outs reqs) = .reverts data := by
  rw [outcomeOf_refused hf]; rfl

theorem revert_at {reqs data outs code} (hf : FailsAt μ cd L env g reqs data)
    (h : Reaches cd code m (.reverts data)) :
    Reaches cd code m (result cd (outcomeOf μ cd L env g outs (upReqs reqs))) := by
  rw [outcomeOf_failsAt hf]; exact h

theorem revert_asked {reqs data outs code} (hf : Refused μ cd L env g reqs data)
    (h : Reaches cd code m (.reverts data)) :
    Reaches cd code m (result cd (outcomeOf μ cd L env g outs reqs)) := by
  rw [refused hf]; exact h

/-- Both success representations denote exactly the selected byte range,
    including an unaligned address, a partial word and an empty result. -/
theorem return_exact (cd : Call) (code s : List Nat) (pc next o len : Nat) (m : Nat → Nat) :
    ∃ out, execI cd code .ret next ⟨pc,o::len::s,m⟩ = .done out ∧
      (match out with
       | .returns ws => some (wordsBytes ws)
       | .raw bs => some bs
       | .reverts _ => none) = some (bytesAt m o len) := by
  simp only [execI]
  split
  · rename_i h
    refine ⟨_, rfl, ?_⟩
    exact congrArg some ((bytesAt_words m (len/32) o).symm.trans
      (congrArg (bytesAt m o) (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h))))
  · exact ⟨_,rfl,rfl⟩

theorem payload_bytes (cd : Call) (off n : Nat) :
    wordsBytes (payload cd off n) =
      bytesAt cd.data off n ++ List.replicate (32*((n+31)/32)-n) 0 := by
  let f := fun i => if i < n then cd.data (off+i) else 0
  have zeros (k o : Nat) (h : n ≤ o) : bytesAt f o k = List.replicate k 0 := by
    induction k generalizing o with
    | zero => rfl
    | succ k ih =>
      rw [bytesAt, ih _ (by omega), List.replicate_succ]
      simp [f, Nat.not_lt.mpr h]
  have data : bytesAt f 0 n = bytesAt cd.data off n :=
    bytesAt_congr _ _ _ (by intro i hi; simp [f,hi])
  unfold payload
  rw [← bytesAt_words, ← Nat.add_sub_of_le (show n ≤ 32*((n+31)/32) by omega),
      bytesAt_add, data, zeros _ _ (by omega), Nat.add_sub_cancel_left]

theorem bytes_abi (cd : Call) (off n : Nat) (unused : List Nat) (fit : n < limit) :
    wordsBytes (encode cd (2::off::n::32::n::unused)) =
      bytesOf 32 32 ++ (bytesOf 32 n ++
        (bytesAt cd.data off n ++ List.replicate (32*((n+31)/32)-n) 0)) := by
  rw [encode, CountedReturn.count, ite_eq_left (by simp), Nat.mod_eq_of_lt fit]
  change wordsBytes (32::n::payload cd off n) = _
  rw [wordsBytes, wordsBytes, payload_bytes]

theorem words_abi (cd : Call) (off n : Nat) (unused : List Nat) (fit : 32*n < limit) :
    encode cd (2::off::32*n::32::n::unused) = 32::n::readWords cd.data off n := by
  rw [encode, CountedReturn.count, ite_eq_left (by simp), Nat.mod_eq_of_lt fit]
  change 32::n::payload cd off (32*n) = _
  unfold payload
  rw [show (32*n+31)/32 = n by omega]
  congr 2
  apply words_eq
  intro i hi
  simp [hi]

theorem static_abi (cd : Call) (xs unused : List Nat) :
    encode cd (xs.length::0::0::(xs ++ unused)) = xs := by
  rw [encode, CountedReturn.count, ite_eq_left (by simp; omega), List.take_left]
  change xs ++ [] = xs
  exact List.append_nil _

namespace Pair
-- [head count, first offset/size, second offset/size, length, present, head...].
-- The optional word is the second tail's ABI length (bytes or elements).
-- Without it the descriptor also covers a single tail or a static result.
def encode (cd : Call) : List Nat → List Nat
  | h::a::n::b::k::v::p::xs =>
    xs.take (count (xs.length+1) h) ++ payload cd a (n % limit) ++
      [v].take (p % 2) ++ payload cd b (k % limit)
  | _ => []

def result (cd : Call) : Outcome → Outcome
  | .returns ws => .returns (encode cd ws)
  | x => x

def bridge : List Instr :=
  [.dup 2, .add, .push 160, .mload, .swap 1, .mstore,
   .push 2, .push 192, .mload, .mod, .push 32, .mul, .add, .push 96]

theorem insert (cd : Call) (code s : List Nat) (m : Nat → Nat) (h : Nat)
    (small : 32*h < 3*limit) :
    Rom.Block cd code bridge (224::32*h::s) m (96::32*(h+loadWord m 192 % 2)::s)
      (storeWord m (224+32*h) (loadWord m 160)) := by
  let a := 32*h
  let b := 224+a
  let v := loadWord m 160
  let k := loadWord m 192 % 2
  let q := storeWord m b v
  have big : 3*limit+256 < W := by decide
  have hb : (a+224)%W = b := by rw [Nat.add_comm, Nat.mod_eq_of_lt (by unfold a; omega)]
  have hp : loadWord q 192 = loadWord m 192 := loadWord_congr fun _ hi =>
    storeWord_out _ _ _ (Or.inl (by unfold b; omega))
  have hk : (32*k)%W = 32*k := Nat.mod_eq_of_lt (by unfold k; omega)
  have ht : (32*k+a)%W = 32*(h+k) := by
    rw [Nat.mod_eq_of_lt (by unfold a k; omega), Nat.mul_add, Nat.add_comm]
  unfold bridge
  refine .cons (t := a::224::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := b::a::s) (n := m) (fun _ _ => by simp only [execI,hb]) <|
    .cons (t := 160::b::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := v::b::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := b::v::a::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 2::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 192::2::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := loadWord m 192::2::a::s) (n := q) (fun _ _ => by simp only [execI,hp]) <|
    .cons (t := k::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 32::k::a::s) (n := q) (fun _ _ => rfl) <|
    .cons (t := 32*k::a::s) (n := q) (fun _ _ => by simp only [execI,hk]) <|
    .cons (t := 32*(h+k)::s) (n := q) (fun _ _ => by simp only [execI,ht]) <|
    .cons (fun _ _ => rfl) .nil

theorem inserted (m : Nat → Nat) (h p v : Nat) (hv : v < W) :
    readWords (storeWord m (224+32*h) v) 224 (h+p%2) =
      readWords m 224 h ++ [v].take (p%2) := by
  rw [split_words]
  congr 1
  · exact words_eq _ _ _ fun _ hi => by rw [storeWord_out _ _ _ (Or.inl (by omega))]
  · rcases (show p%2 = 0 ∨ p%2 = 1 by omega) with h | h <;>
      simp [h, readWords, loadWord_store_same, Nat.mod_eq_of_lt hv]

def check (μ : Nat) (c : Ctx) (s : CState) : Bool :=
  let slots := c.outs.length - 7
  decide (7 ≤ c.outs.length ∧ 32*(slots+1) < limit) &&
    checkOuts μ c s.mem 0 c.outs &&
    match Rom.trace c (program (slots+1) ++ suffixFor 224 64 ++ bridge ++ suffixFor 224 128) s.pc with
    | some pc => c.instr pc == some (.ret,1)
    | none => false

theorem sound [Modulus μ] (hc : CtxOk g c) (ok : check μ c s = true)
    (hm : StateOk μ cd L env g s m) :
    Reaches cd c.code m (result cd (.returns (c.outs.map (den μ cd L env g)))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨size,fit⟩,outs⟩,trace⟩ := ok
  split at trace
  · rename_i last ht
    have ret := eq_of_beq trace
    have read := checkOuts_sound hc hm.2.2 c.outs 0 outs
    let slots := c.outs.length - 7
    let h := count (slots+1) (loadWord m.mem 0)
    have le : h ≤ slots := by unfold h count; split <;> omega
    change 32*(slots+1) < limit at fit
    have big : limit < W := by decide
    rw [← read, show c.outs.length = slots+7 by unfold slots; omega]
    change Reaches cd c.code m (.returns (encode cd (loadWord m.mem 0 :: loadWord m.mem 32 ::
      loadWord m.mem 64 :: loadWord m.mem 96 :: loadWord m.mem 128 :: loadWord m.mem 160 ::
      loadWord m.mem 192 :: readWords m.mem 224 slots)))
    rw [encode, length_words, takeWords _ _ _ _ le]
    rw [← hm.1] at ht
    let n := loadWord m.mem 64 % limit
    let u := h + (n+31)/32
    let y := buffer cd m.mem (224+32*h) (loadWord m.mem 32) n
    let z := storeWord y (224+32*u) (loadWord y 160)
    have hy (i : Nat) (hi : i ≤ 192) : loadWord y i = loadWord m.mem i := by
      apply loadWord_congr
      intro j hj
      unfold y
      rw [buffer, copyData, ite_eq_right (by omega), storeWord_out _ _ _ (Or.inl (by omega))]
    have hz (i : Nat) (hi : i ≤ 192) : loadWord z i = loadWord m.mem i :=
      Eq.trans (loadWord_congr fun _ hj => storeWord_out _ _ _ (Or.inl (by omega))) (hy i hi)
    have hn : n < limit := Nat.mod_lt _ (by decide)
    have wide : 256 < limit := by decide
    have hu : 32*u < 3*limit := by unfold u; omega
    have final := blockFor 224 128 96 (by decide) cd c.code m.stack z (u+loadWord y 192%2) (by omega)
    rw [hz 128 (by decide), hz 96 (by decide)] at final
    apply Rom.Block.back hc (back_reaches cd c.code _)
      ((((setup cd _ m.stack m.mem _ (Nat.lt_trans fit big)).append
          (blockFor 224 64 32 (by decide) cd _ _ _ h (by omega))).append
          (insert cd _ _ y u hu)).append final) ht
    apply reaches_done
    simp only [step, instr_decode hc ret, execI, Nat.mul_mod_right, ite_true,
      Nat.mul_div_cancel_left _ (by decide : 0 < 32), contentsFor, z,
      inserted _ _ _ _ (loadWord_lt _ _), hy 192 (by decide), hy 160 (by decide)]
    simp only [y, u, contentsFor, n, h]
  · cases trace

theorem last_held [Modulus μ] (hc : CtxOk g c) (ok : check μ c s = true)
    (hm : StateOk μ cd L env g s m) {reqs} (hr : Held μ cd L env g reqs) :
    Reaches cd c.code m (result cd (outcomeOf μ cd L env g c.outs (upReqs reqs))) := by
  rw [outcomeOf_held hr]
  exact sound hc ok hm

theorem last_asked [Modulus μ] (hc : CtxOk g c) (ok : check μ c s = true)
    (hm : StateOk μ cd L env g s m) {reqs} (hr : Asked μ cd L env g reqs) :
    Reaches cd c.code m (result cd (outcomeOf μ cd L env g c.outs reqs)) := by
  rw [outcomeOf_asked hr]
  exact sound hc ok hm

theorem refused {reqs data outs} (hf : Refused μ cd L env g reqs data) :
    result cd (outcomeOf μ cd L env g outs reqs) = .reverts data := by
  rw [outcomeOf_refused hf]; rfl

theorem revert_at {reqs data outs code} (hf : FailsAt μ cd L env g reqs data)
    (h : Reaches cd code m (.reverts data)) :
    Reaches cd code m (result cd (outcomeOf μ cd L env g outs (upReqs reqs))) := by
  rw [outcomeOf_failsAt hf]; exact h

theorem revert_asked {reqs data outs code} (hf : Refused μ cd L env g reqs data)
    (h : Reaches cd code m (.reverts data)) :
    Reaches cd code m (result cd (outcomeOf μ cd L env g outs reqs)) := by
  rw [refused hf]; exact h

end Pair
end Adder.Kernel.DynamicReturn
