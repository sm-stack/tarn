/- Allocation at a reusable cursor. A discarded payload may contain
arbitrary bytes. Clear it before exposing its descriptor. -/
import Adder.Proof.Reopen
import Adder.Proof.Snapshot

namespace Adder.Kernel.WordCopy

variable {c : Ctx} {cd : Call} {g : List Node} {Q : Machine → Prop}

/-- Count above cursor, payload address on exit. -/
def reserveCode : List Instr :=
  [.dup 1, .dup 3, .mstore, .push 5, .shl, .swap 1, .push 32, .add,
   .swap 1, .push 0, .not, .dup 3, .codecopy]

def reserve (code : List Nat) (m : Memory) (p n : Nat) :=
  copyCode code (W-1) (p+32) (32*n) (storeWord m p n)

theorem reserveBlock (code : List Nat) (m : Memory) (s : List Nat) (p n : Nat)
    (room : p + 32*(n+1) < W) :
    Rom.Block cd code reserveCode (n::p::s) m ((p+32)::s) (reserve code m p n) := by
  let h := storeWord m p n
  unfold reserveCode
  exact .cons (t := n::n::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := p::n::n::p::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := n::p::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := 5::n::p::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := (32*n)::p::s) (n := h) (fun pc d => by
      simp only [execI, ite_eq_left (by decide : 5 < 256), show 2^5 = 32 by decide, Nat.mul_comm n 32,
        Nat.mod_eq_of_lt (show 32*n < W by omega)]) <|
    .cons (t := p::(32*n)::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := 32::p::(32*n)::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := (p+32)::(32*n)::s) (n := h) (fun _ _ => by
      simp only [execI,Nat.add_comm 32 p,Nat.mod_eq_of_lt (show p+32 < W by omega)]) <|
    .cons (t := (32*n)::(p+32)::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := 0::(32*n)::(p+32)::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := (W-1)::(32*n)::(p+32)::s) (n := h) (fun _ _ => rfl) <|
    .cons (t := (p+32)::(W-1)::(32*n)::(p+32)::s) (n := h) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil

theorem reserveOutside (code : List Nat) (m : Memory) (p n i : Nat)
    (outside : i < p ∨ p + 32*(n+1) ≤ i) :
    reserve code m p n i = m i := by
  simp only [reserve, copyCode, ite_eq_right (show ¬(p+32 ≤ i ∧ i < p+32+32*n) by omega)]
  exact storeWord_out _ _ _ (by omega)

theorem reserveHolds (code : List Nat) (m : Memory) (p n : Nat)
    (short : code.length < W) (room : p + 32*(n+1) < W) :
    Holds (reserve code m p n) [p] [List.replicate n 0] := by
  let u := reserve code m p n
  have clear : ∀ k, p+32 ≤ k → k < p+32+32*n → u k = 0 := by
    intro k lo hi
    simp only [u,reserve,copyCode,ite_eq_left (And.intro lo hi),getD_of_ge code (i := W-1+(k-(p+32))) (by omega),Nat.zero_mod]
  have zs : ∀ l q, p+32 ≤ q → q + 32*l ≤ p+32+32*n →
      readWords u q l = List.replicate l 0 := by
    intro l
    induction l with
    | zero => intros; rfl
    | succ l ih =>
      intro q lo hi
      rw [readWords, List.replicate_succ, loadWord_zero (fun i hi => clear _ (by omega) (by omega)),
        ih _ (by omega) (by omega)]
  have hdr : loadWord u p = loadWord (storeWord m p n) p := by
    apply loadWord_congr
    intro i hi
    simp only [u,reserve,copyCode,ite_eq_right (show ¬(p+32 ≤ p+i ∧ p+i < p+32+32*n) by omega)]
  simp only [Holds, List.length_replicate,readWords, and_true]
  rw [hdr,loadWord_store_same,Nat.mod_eq_of_lt (show n < W by omega),zs n _ (by omega) (by omega)]

/-- The first pass builds a new header and copies only the payload. This is
    a transfer of the full object, even when the payload is empty. -/
theorem stageTransfer (code : List Nat) (m : Memory) (src dst n : Nat)
    (header : loadWord m src = n) (before : src + 32*(n+1) ≤ dst)
    (short : code.length < W) (room : dst + 32*(n+1) < W) :
    Transfer 0 m (move n (src+32) (dst+32) (reserve code m dst n)) src dst n := by
  have clean := reserveHolds code m dst n short room
  simp only [Holds,List.length_replicate,readWords,List.cons.injEq] at clean
  constructor
  · rw [readWords,readWords,header,copied _ _ _ _ (.inr (by omega))]
    apply List.cons.injEq _ _ _ _ |>.mpr
    constructor
    · refine Eq.trans ?_ clean.1.1
      apply loadWord_congr
      intro i hi
      exact outside _ _ _ _ (.inl (by omega))
    · apply unchanged
      intro k _ hk
      exact reserveOutside _ _ _ _ _ (.inl (by omega))
  · intro i _ hi
    exact (outside _ _ _ _ (by omega)).trans (reserveOutside _ _ _ _ _ hi)

/-- Staging from a descriptor uses the logical length, even when the
    incoming header no longer contains that length. -/
def stagePayload (code : List Nat) (m : Memory) (src dst n : Nat) :=
  move n src (dst+32) (reserve code m dst n)

theorem stageBelow {code : List Nat} {m : Memory} {src dst n k : Nat} (h : k < dst) :
    stagePayload code m src dst n k = m k :=
  (outside _ _ _ _ (.inl (by omega : k < dst+32))).trans (reserveOutside _ _ _ _ _ (.inl h))

theorem stageAbove {code : List Nat} {m : Memory} {src dst n k : Nat}
    (h : dst + 32*(n+1) ≤ k) : stagePayload code m src dst n k = m k :=
  (outside _ _ _ _ (.inr (by omega : dst+32+32*n ≤ k))).trans (reserveOutside _ _ _ _ _ (.inr h))

theorem stageWords (code : List Nat) (m : Memory) (src dst n : Nat)
    (h : src + 32*n ≤ dst) :
    readWords (stagePayload code m src dst n) (dst+32) n = readWords m src n := by
  rw [stagePayload, copied _ _ _ _ (.inr (by omega))]
  exact unchanged _ _ fun _ _ hi => reserveOutside _ _ _ _ _ (.inl (Nat.lt_of_lt_of_le hi h))

theorem stagePair (code : List Nat) (m : Memory) (p q dst : Nat) (a b : List Nat)
    (hp : p + 32*a.length ≤ dst) (hq : q + 32*b.length ≤ dst)
    (ha : readWords m p a.length = a) (hb : readWords m q b.length = b) :
    let u := stagePayload code m p dst a.length
    let v := stagePayload code u q (dst+width a) b.length
    Payloads v (pointers dst [a,b]) [a,b] ∧ ∀ k, k < dst → v k = m k := by
  intro u v
  refine ⟨⟨?_, ?_, trivial⟩, fun k hk => (stageBelow (by omega : k < dst + width a)).trans (stageBelow hk)⟩
  · refine Eq.trans (unchanged _ _ (m := u) (fun k _ hi => stageBelow ?_)) ?_
    · unfold width; omega
    · exact (stageWords _ _ _ _ _ hp).trans ha
  · rw [show v = stagePayload code u q (dst+width a) b.length from rfl,
        stageWords _ _ _ _ _ (by omega)]
    exact (unchanged b.length q (m := m) (m' := u) (fun k _ hi => stageBelow (Nat.lt_of_lt_of_le hi hq))).trans hb

theorem transferBulk (hc : CtxOk g c) (hq : Back cd c.code Q) {pc floor : Nat}
    (ok : Snapshot.bulkCheck c pc = true) (n src dst : Nat) (s : List Nat) (m : Memory)
    (k : ∀ u, Transfer floor m u src dst n → Q ⟨pc+3,dst::s,u⟩) :
    Q ⟨pc,32*(n+1)::src::dst::s,m⟩ :=
  Snapshot.bulkBack hc hq ok (n+1) src dst s m
    (k _ ⟨bulk_copied .., fun _ _ h => bulk_outside _ _ _ _ h⟩)

/-- An inline forward copy provides exactly the same transfer as a
    shared routine. No caller scratch words are clobbered. -/
theorem transferInline (hc : CtxOk g c) (hq : Back cd c.code Q) {pc floor : Nat}
    (ok : Snapshot.check c pc = true) (n src dst : Nat) (s : List Nat) (m : Memory)
    (hs : src + 32*(n+1) < W) (hd : dst + 32*(n+1) < W)
    (direction : dst ≤ src ∨ src + 32*(n+1) ≤ dst)
    (k : ∀ u, Transfer floor m u src dst n → Q ⟨pc+41,dst::s,u⟩) :
    Q ⟨pc,32*(n+1)::src::dst::s,m⟩ :=
  Snapshot.back hc hq ok (n+1) src dst s m hs hd
    (k _ ⟨copied _ _ _ _ direction, fun _ _ h => outside _ _ _ _ h⟩)

/-- Open a downward move at a single-object back edge. In particular,
    the header is part of the moved object even for an empty payload. -/
theorem Transfer.slideOne {m t : Memory} {src dst n : Nat} {a : List Nat}
    (h : Transfer 0 m t src dst n) (order : dst ≤ src)
    (fit : src + 32*(n+1) < W) (len : a.length = n)
    (data : readWords m src (n+1) = n :: a) :
    readWords t (dst+32) n = a := by
  subst n
  have moves : Moves 0 m t dst [src] [a] := .cons h (.nil _ _)
  have moved := moves.downward_ok
    (by simp only [downward, Bool.and_true, decide_eq_true_eq]; exact ⟨order, fit⟩)
    (Nat.zero_le _) ⟨data, trivial⟩
  exact (List.cons.inj moved.1).2


/-- Stack-only shared copy. A call passes the same three operands as
    the inline form. Both JUMPDESTs and the exact return PC are checked. -/
def sharedCopy (c : Ctx) (p entry : Nat) : Bool :=
  decide (Rom.trace c [.push (p+7), .push entry] p = some (p+6)) &&
  decide (c.instr (p+6) = some (.jump,1)) && c.dest entry &&
  decide (Rom.trace c [.jumpdest,.swap 3,.swap 2,.swap 1] entry = some (entry+4)) &&
  Snapshot.check c (entry+4) &&
  decide (c.instr (entry+45) = some (.swap 1,1)) &&
  decide (c.instr (entry+46) = some (.jump,1)) &&
  c.dest (p+7) && decide (c.instr (p+7) = some (.jumpdest,1))

theorem sharedBack (hc : CtxOk g c) (hq : Back cd c.code Q) {p entry : Nat}
    (ok : sharedCopy c p entry = true) (n src dst : Nat) (s : List Nat) (m : Memory)
    (hs : src + 32*n < W) (hd : dst + 32*n < W)
    (k : Q ⟨p+8,dst::s,move n src dst m⟩) :
    Q ⟨p,32*n::src::dst::s,m⟩ := by
  simp only [sharedCopy, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨args,jump⟩,to⟩,setup⟩,copy⟩,swap⟩,leave⟩,ret⟩,last⟩ := ok
  let t := 32*n::src::dst::s
  have push : Rom.Block cd c.code [.push (p+7),.push entry] t m (entry::(p+7)::t) m :=
    .cons (t := (p+7)::t) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  have start : Rom.Block cd c.code [.jumpdest,.swap 3,.swap 2,.swap 1]
      ((p+7)::t) m (32*n::src::dst::(p+7)::s) m :=
    .cons (t := (p+7)::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := dst::32*n::src::(p+7)::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := src::32*n::dst::(p+7)::s) (n := m) (fun _ _ => rfl) <|
    .cons (fun _ _ => rfl) .nil
  refine push.back hc hq args (hq _ _ ?_ (start.back hc hq setup ?_))
  · simp only [step,instr_decode hc jump,execI,dest_sound hc to,ite_true]
  refine Snapshot.back hc hq copy n src dst _ m hs hd ?_
  have finish := hq ⟨p+7,dst::s,move n src dst m⟩ _ (by rw [step,instr_decode hc last]; rfl) k
  have back := hq ⟨entry+46,(p+7)::dst::s,move n src dst m⟩ _
    (by simp only [step,instr_decode hc leave,execI,dest_sound hc ret,ite_true]) finish
  exact hq _ _ (by rw [step,instr_decode hc swap]; rfl) back

/-- Shared and inline sites supply the same premise to Moves.cons,
    including when the only word copied is the length header. -/
theorem transferShared (hc : CtxOk g c) (hq : Back cd c.code Q) {pc entry floor : Nat}
    (ok : sharedCopy c pc entry = true) (n src dst : Nat) (s : List Nat) (m : Memory)
    (hs : src + 32*(n+1) < W) (hd : dst + 32*(n+1) < W)
    (direction : dst ≤ src ∨ src + 32*(n+1) ≤ dst)
    (k : ∀ u, Transfer floor m u src dst n → Q ⟨pc+8,dst::s,u⟩) :
    Q ⟨pc,32*(n+1)::src::dst::s,m⟩ :=
  sharedBack hc hq ok (n+1) src dst s m hs hd
    (k _ ⟨copied _ _ _ _ direction, fun _ _ h => outside _ _ _ _ h⟩)

def linkedSnapshot (entry : Nat) := Snapshot.runWith (fun c pc => sharedCopy c pc entry) 8

theorem linkedSnapshot_to {μ : Nat} {L : Loops} {env : Env} {s t : CState} {m : Machine} {r entry : Nat}
    (hc : CtxOk g c) (hq : Back cd c.code Q) (ok : linkedSnapshot entry c r s = some t)
    (st : AState μ cd L env g s m) (k : ∀ m', AState μ cd L env g t m' → Q m') : Q m :=
  Snapshot.copyWith outside (fun _ _ _ _ h => copied _ _ _ _ (.inr h)) (trace := fun c pc => sharedCopy c pc entry) (width := 8)
    (fun h => sharedBack hc hq h) hc ok st k

end Adder.Kernel.WordCopy
