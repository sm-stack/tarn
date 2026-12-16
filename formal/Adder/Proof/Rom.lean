/-
A literal lookup is a short straight-line program between two region
states. Check the packed bytes once, independently of all the sites
that read that table. Only the scratch bytes written are forgotten.
-/
import Adder.Proof.Facts

namespace Adder.Kernel.Rom

variable {μ : Nat} {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}

/-- Advance through the code once. getD supplies the omitted zero suffix. -/
def entries (w : Nat) : List Nat → List Nat → Bool
  | _, [] => true
  | bs, x :: xs => (beNat (bytesAt (fun j => bs.getD j 0) 0 w) 0 == x) && entries w (drop w bs) xs

theorem entry {w : Nat} {bs : List Nat} : ∀ (xs : List Nat) (i : Nat),
    entries w bs xs = true → i < xs.length →
    beNat (bytesAt (fun j => (drop (i*w) bs).getD j 0) 0 w) 0 = nth xs i
  | [], _, _, h => by cases h
  | _ :: _, 0, h, _ => by
    simp only [entries, Bool.and_eq_true, beq_iff_eq] at h
    simpa only [Nat.zero_mul, drop, nth] using h.1
  | x :: xs, i+1, h, hi => by
    simp only [entries, Bool.and_eq_true] at h
    have e := entry (bs := drop w bs) xs i h.2 (by simpa using hi)
    rw [Nat.succ_mul, Nat.add_comm, nth]
    simp only [drop_drop] at e
    exact e

/-- The high n bytes do not depend on the remaining bytes. -/
theorem high (f : Nat → Nat) (o n : Nat) : ∀ d,
    beNat (bytesAt f o (n+d)) 0 / 256^d = beNat (bytesAt f o n) 0
  | 0 => by simp
  | d+1 => by
    rw [← Nat.add_assoc, bytesAt_add f (n+d) 1 o, bytesAt, bytesAt, beNat_append,
        Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have h : ∀ a : Nat, (a * 256 + f (o + (n+d)) % 256) / 256 = a := by
      intro a
      omega
    rw [h, high f o n d]

theorem copied (code : List Nat) (base i w dest : Nat) (mem : Nat → Nat)
    {xs : List Nat} (he : entries w (drop base code) xs = true) (hi : i < xs.length) (hw : w ≤ 32) :
    loadWord (copyCode code (base+i*w) dest w mem) dest / 2^(256-8*w) = nth xs i := by
  have h := entry xs i he hi
  simp only [drop_drop] at h
  have hp : (2 : Nat)^(256-8*w) = 256^(32-w) := by
    rw [show 256 - 8*w = 8*(32-w) by rw [Nat.mul_sub], Nat.pow_mul]
  have e := high (copyCode code (base+i*w) dest w mem) dest w (32-w)
  rw [Nat.add_sub_of_le hw] at e
  rw [loadWord, hp, e, ← h]
  apply congrArg (fun bs => beNat bs 0)
  apply bytesAt_congr
  intro j hj
  simp only [copyCode, ite_eq_left (show dest ≤ dest+j ∧ dest+j < dest+w from ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩),
    Nat.add_sub_cancel_left, Nat.mod_mod, Nat.zero_add, getD_drop]

def trace (c : Ctx) : List Instr → Nat → Option Nat
  | [], pc => some pc
  | i :: rest, pc =>
    match c.instr pc with
    | some (j,d) => if i = j then trace c rest (pc+d) else none
    | none => none

/-- Interpret a short block with the actual EVM instruction semantics. -/
inductive Block (cd : Call) (code : List Nat) :
    List Instr → List Nat → (Nat → Nat) → List Nat → (Nat → Nat) → Prop
  | nil {s m} : Block cd code [] s m s m
  | cons {i is s m t n u p}
      (step : ∀ pc d, execI cd code i (pc+d) ⟨pc,s,m⟩ = .next ⟨pc+d,t,n⟩)
      (tail : Block cd code is t n u p) : Block cd code (i::is) s m u p

theorem Block.append {code is js s m t n u p}
    (a : Block cd code is s m t n) (b : Block cd code js t n u p) :
    Block cd code (is ++ js) s m u p := by
  induction a with
  | nil => exact b
  | cons e _ ih => exact .cons e (ih b)

theorem Block.back (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {is s m t p} (a : Block cd c.code is s m t p) {pc pc'} (h : trace c is pc = some pc') :
    Q ⟨pc',t,p⟩ → Q ⟨pc,s,m⟩ := by
  induction a generalizing pc with
  | nil => simp [trace] at h; subst pc'; exact id
  | @cons i is s m t n u p e _ ih =>
    simp only [trace] at h
    split at h
    · rename_i j d hi
      split at h
      · rename_i hij
        subst j
        exact fun q => hq _ _ (by rw [step, instr_decode hc hi]; exact e pc d) (ih h q)
      · cases h
    · cases h

def guardCode (len : Nat) : List Instr :=
  [.push len, .dup 2, .lt, .dup 1, .swap 2, .mul]

theorem guardBlock (code : List Nat) (len x : Nat) (s : List Nat) (mem : Nat → Nat) :
    let b := if x < len then 1 else 0
    Block cd code (guardCode len) (x::s) mem ((x*b)%W :: b :: s) mem := by
  unfold guardCode
  dsimp only
  let b := if x < len then 1 else 0
  exact .cons (t := len::x::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := x::len::x::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := b::x::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := b::b::x::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := x::b::b::s) (n := mem) (fun _ _ => rfl) <|
    .cons (t := (x*b)%W :: b :: s) (n := mem) (fun _ _ => rfl) .nil

def copyInstr : Option Nat → List Instr
  | none => [.codecopy]
  | some addr => [.push addr, .extcodecopy]

def source (cd : Call) (code : List Nat) : Option Nat → List Nat
  | none => code
  | some addr => cd.chain.codeAt (addr % 2^160)

theorem copyBlock (code : List Nat) (addr : Option Nat) (dest off w : Nat)
    (s : List Nat) (mem : Nat → Nat) :
    Block cd code (copyInstr addr) (dest::off::w::s) mem s
      (copyCode (source cd code addr) off dest w mem) := by
  cases addr with
  | none => exact .cons (t := s) (n := copyCode code off dest w mem) (fun _ _ => rfl) .nil
  | some a =>
    exact .cons (t := a::dest::off::w::s) (n := mem) (fun _ _ => rfl)
      (.cons (fun pc d => extcodecopy_step cd code pc (pc+d) a dest off w s mem) .nil)

def readCode (addr : Option Nat) (base dest w : Nat) : List Instr :=
  ([.push base, .add, .push w, .swap 1, .push dest] ++ copyInstr addr) ++ [.push dest, .mload]

theorem readBlock (code : List Nat) (addr : Option Nat) (base dest w x : Nat) (s : List Nat) (mem : Nat → Nat) :
    let m := copyCode (source cd code addr) ((base+x)%W) dest w mem
    Block cd code (readCode addr base dest w) (x::s) mem (loadWord m dest :: s) m := by
  unfold readCode
  dsimp only
  let a := (base+x)%W
  let m := copyCode (source cd code addr) a dest w mem
  have prep : Block cd code [.push base, .add, .push w, .swap 1, .push dest]
      (x::s) mem (dest::a::w::s) mem := by
    exact .cons (t := base::x::s) (n := mem) (fun _ _ => rfl) <|
      .cons (t := a::s) (n := mem) (fun _ _ => rfl) <|
      .cons (t := w::a::s) (n := mem) (fun _ _ => rfl) <|
      .cons (t := a::w::s) (n := mem) (fun _ _ => rfl) <|
      .cons (t := dest::a::w::s) (n := mem) (fun _ _ => rfl) .nil
  exact (prep.append (copyBlock code addr dest a w s mem)).append <|
    .cons (t := dest::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := loadWord m dest::s) (n := m) (fun _ _ => rfl) .nil

def scale (k : Nat) : List Instr := if k = 0 then [] else [.push k, .shl]
def trim (w : Nat) : List Instr := if w = 32 then [] else [.push (256-8*w), .shr]

theorem scaleBlock (code : List Nat) (x k : Nat) (s : List Nat) (mem : Nat → Nat)
    (hk : k ≤ 5) (hx : x*2^k < W) : Block cd code (scale k) (x::s) mem (x*2^k::s) mem := by
  unfold scale
  split
  · subst k; simp; exact .nil
  · have h : (if k < 256 then (x*2^k)%W else 0) = x*2^k := by rw [ite_eq_left (by omega), Nat.mod_eq_of_lt hx]
    exact .cons (n := mem) (t := k::x::s) (fun _ _ => rfl)
      (.cons (n := mem) (t := x*2^k::s) (fun _ _ => by simp only [execI, h]) .nil)

theorem trimBlock (code : List Nat) (x w : Nat) (s : List Nat) (mem : Nat → Nat)
    (hw : 0 < w) : Block cd code (trim w) (x::s) mem (x / 2^(256-8*w)::s) mem := by
  unfold trim
  split
  · subst w; simp; exact .nil
  · exact .cons (n := mem) (t := (256-8*w)::x::s) (fun _ _ => rfl)
      (.cons (n := mem) (t := x / 2^(256-8*w)::s)
        (fun _ _ => by simp only [execI, ite_eq_left (show 256-8*w < 256 by omega)]) .nil)

def lost (dest w : Nat) : Seg := ⟨.gone dest,w,.any,0⟩

theorem memory {ws : List Seg} {mem : Nat → Nat} (code : List Nat) (o d w : Nat)
    (hm : MemOk μ cd L env g ws mem) (hr : RegsOk μ cd L env g ws mem) :
    MemOk μ cd L env g (lost d w :: ws) (copyCode code o d w mem) ∧
    RegsOk μ cd L env g (lost d w :: ws) (copyCode code o d w mem) := by
  constructor
  · intro asm h
    obtain ⟨h1,h2⟩ := hm asm h
    constructor
    · intro k t ht
      change (if k + 32 ≤ d ∨ d + w ≤ k then wordTag asm ws k else none) = some t at ht
      by_cases hk : k + 32 ≤ d ∨ d + w ≤ k
      · rw [ite_eq_left hk] at ht
        rw [loadWord_congr (g := mem) (fun j hj => by
          simp only [copyCode, ite_eq_right (show ¬(d ≤ k+j ∧ k+j < d+w) by omega)])]
        exact h1 k t ht
      · rw [ite_eq_right hk] at ht; cases ht
    · intro k t i ht
      change (if d ≤ k ∧ k < d+w then none else byteTag asm ws k) = some (t,i) at ht
      by_cases hk : d ≤ k ∧ k < d+w
      · rw [ite_eq_left hk] at ht; cases ht
      · rw [ite_eq_right hk] at ht
        simp only [copyCode, ite_eq_right hk]
        exact h2 k t i ht
  · apply regsOk_grew _ hr
    refine ⟨[lost d w],rfl,?_,?_⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      intro j lo e
      cases e
    · intro k hk
      exact ite_eq_right (hk _ List.mem_cons_self)


/-- Code metadata, separate from the proof that the code contains the bytes. -/
structure Table where
  base : Nat
  shift : Nat
  len : Nat
  deriving DecidableEq

def Table.width (t : Table) := 2^t.shift

def imageOk (code : List Nat) (t : Table) (xs : List Nat) : Bool :=
  decide (t.shift ≤ 5 ∧ t.base + t.len * t.width < W ∧ t.len = xs.length) &&
    entries t.width (drop t.base code) xs

/-- A node of a particular graph is the table certified at this offset. -/
def Loaded (c : Ctx) (a : Nat) (t : Table) (image : List Nat := c.code) : Prop :=
  ∃ xs, c.node a = some (.alit xs) ∧ imageOk image t xs = true

theorem loaded {a t xs image} (h : imageOk image t xs = true) (ha : c.node a = some (.alit xs)) :
    Loaded c a t image := ⟨xs,ha,h⟩

def core (addr : Option Nat) (t : Table) (d : Nat) :=
  (scale t.shift ++ readCode addr t.base d t.width) ++ trim t.width

theorem coreBlock {code t xs} {addr : Option Nat} (h : imageOk (source cd code addr) t xs = true) (d x : Nat) (s : List Nat)
    (mem : Nat → Nat) (hx : x < t.len) :
    Block cd code (core addr t d) (x::s) mem (nth xs x::s)
      (copyCode (source cd code addr) (t.base+x*t.width) d t.width mem) ∧ nth xs x < W := by
  simp only [imageOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk,hb,hl⟩,he⟩ := h
  have hw : t.width ≤ 32 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hp : 0 < t.width := Nat.pow_pos (by decide)
  have hh := Nat.mul_le_mul_right t.width (Nat.le_of_lt hx)
  have hm : t.base+x*t.width < W := by omega
  have hs : x*t.width < W := by omega
  have hs' := scaleBlock (cd := cd) code x t.shift s mem hk hs
  have hr := readBlock (cd := cd) code addr t.base d t.width (x*t.width) s mem
  dsimp only at hr
  rw [Nat.mod_eq_of_lt hm] at hr
  let m := copyCode (source cd code addr) (t.base+x*t.width) d t.width mem
  have ht := trimBlock (cd := cd) code (loadWord m d) t.width s m hp
  have e := copied (source cd code addr) t.base x t.width d mem he (hl ▸ hx) hw
  rw [← e]
  exact ⟨(hs'.append hr).append ht, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (loadWord_lt _ _)⟩

def program (addr : Option Nat) (t : Table) (d : Nat) (guarded : Bool) : List Instr :=
  if guarded then (guardCode t.len ++ core addr t d) ++ [.mul] else core addr t d

theorem lookupBlock {code t xs} {addr : Option Nat} (h : imageOk (source cd code addr) t xs = true) (d x : Nat) (s : List Nat)
    (mem : Nat → Nat) (hx : x < W) (guarded : Bool) (hn : 0 < t.len)
    (inside : guarded = false → x < t.len) :
    ∃ off, Block cd code (program addr t d guarded) (x::s) mem (nth xs x::s)
      (copyCode (source cd code addr) off d t.width mem) ∧ nth xs x < W := by
  cases guarded with
  | false => exact ⟨_, coreBlock h d x s mem (inside rfl)⟩
  | true =>
    have g := guardBlock (cd := cd) code t.len x s mem
    dsimp only at g
    by_cases hi : x < t.len
    · rw [ite_eq_left hi, Nat.mul_one, Nat.mod_eq_of_lt hx] at g
      obtain ⟨b,hb⟩ := coreBlock (cd := cd) h d x (1::s) mem hi
      refine ⟨t.base+x*t.width, (g.append b).append ?_, hb⟩
      refine .cons (n := _) (t := nth xs x :: s) ?_ .nil
      intro pc len
      simp only [execI,Nat.mul_one,Nat.mod_eq_of_lt hb]
    · rw [ite_eq_right hi, Nat.mul_zero, Nat.zero_mod] at g
      obtain ⟨b,_⟩ := coreBlock (cd := cd) h d 0 (0::s) mem hn
      have hl : t.len = xs.length := by
        simp only [imageOk, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.2.2
      rw [nth_past xs x (by omega)]
      refine ⟨t.base+0*t.width, (g.append b).append ?_, by decide⟩
      refine .cons (n := _) (t := 0 :: s) ?_ .nil
      intro pc len
      simp only [execI,Nat.mul_zero,Nat.zero_mod]


/-- Check a lookup against previously certified data. This check has no
    traversal of the table or of the code list. -/
def lookupOk (μ : Nat) (c : Ctx) (t : Table) (a r x d : Nat) (guarded : Bool)
    (F : List (Nat × Nat)) (s u : CState) (addr : Option Nat := none) : Bool :=
  match s.tags with
  | [] => false
  | v :: vs =>
    decide (c.node r = some (.aget a x) ∧ a < r ∧ x < r ∧ 0 < t.len ∧ 32 ≤ d ∧
      exactIs μ c v x = true ∧ (guarded = false → (x,a) ∈ F) ∧
      trace c (program addr t d guarded) s.pc = some u.pc ∧
      u.tags = .is r :: vs ∧ u.mem = lost d t.width :: s.mem)

theorem lookupFrom_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {a r x d t guarded F s u} {addr : Option Nat} (ht : Loaded c a t (source cd c.code addr))
    (h : lookupOk μ c t a r x d guarded F s u addr = true)
    (hf : Within μ cd L env g F) {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  obtain ⟨xs,ha,he⟩ := ht
  obtain ⟨⟨hp,hs,hmem⟩,hr⟩ := hm
  cases m with | mk pc stack mem =>
  dsimp only at hp hs hmem hr
  subst pc
  unfold lookupOk at h
  cases hts : s.tags with
  | nil => simp [hts] at h
  | cons v vs =>
    rw [hts] at h hs
    cases stack with
    | nil => cases hs
    | cons y ys =>
      obtain ⟨hn,hal,hxl,hlen,_,hx,hi,htrace,hu,hw⟩ := of_decide_eq_true h
      obtain ⟨hy,hyw⟩ := exactIs_sound hc hs.1 hx
      have ea := aden_alit μ cd L env g (ctx_node hc ha)
      have er := den_aget μ cd L env g (ctx_node hc hn) hal hxl
      rw [ea, ← hy] at er
      have inside : guarded = false → y < t.len := by
        intro hguard
        have hlt := hf x a (hi hguard)
        simp only [imageOk, Bool.and_eq_true, decide_eq_true_eq] at he
        rwa [hy, he.1.2.2, ← ea]
      obtain ⟨off,hb,hlt⟩ := lookupBlock (cd := cd) he d y ys mem hyw guarded hlen inside
      apply hb.back hc hq htrace
      apply k
      obtain ⟨hm',hr'⟩ := memory (source cd c.code addr) off d t.width hmem hr
      rw [AState,StateOk,hu,hw]
      exact ⟨⟨rfl,⟨⟨er.symm,hlt⟩,hs.2⟩,hm'⟩,hr'⟩

theorem lookup_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {a r x d t guarded F s u} (ht : Loaded c a t)
    (h : lookupOk μ c t a r x d guarded F s u = true)
    (hf : Within μ cd L env g F) {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  exact lookupFrom_to (addr := none) hc hq ht h hf hm k

theorem external_to [Modulus μ] (hc : CtxOk g c) {Q : Machine → Prop} (hq : Back cd c.code Q)
    {a r x d t guarded F s u addr image} (pin : cd.chain.codeAt (addr % 2^160) = image)
    (ht : Loaded c a t image) (h : lookupOk μ c t a r x d guarded F s u (some addr) = true)
    (hf : Within μ cd L env g F) {m : Machine} (hm : AState μ cd L env g s m)
    (k : ∀ m', AState μ cd L env g u m' → Q m') : Q m := by
  subst image
  exact lookupFrom_to hc hq ht h hf hm k

/-- info: 'Adder.Kernel.Rom.external_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms external_to

/-- info: 'Adder.Kernel.Rom.lookup_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms lookup_to

end Adder.Kernel.Rom
