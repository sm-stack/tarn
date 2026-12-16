/-
A forward word copy for relocating array payloads. The loop is entered
with a source cursor, a modular displacement and an exclusive limit.
This checks the loop itself. Its callers must still prove the bounds,
copy direction, stack arguments and return address.
-/
import Adder.Proof.Rom
import Adder.Proof.ArrLoop

namespace Adder.Kernel.WordCopy

section
variable {μ : Nat} {cd : Call} {L : Loops} {g : List Node} {e : Env} {r : Nat}

/-- A returned allocation changes the physical layout. Tests and completed
    calls still describe the same nodes in the caller's registers. -/
theorem chosenAt (layout : Env) {b : Bool} (h : Chosen (den μ cd L e g r) b) :
    Chosen (den μ cd L (withRegs layout e) g r) b := by
  rw [den_regs]
  exact h

theorem ranAt (layout : Env) (h : Ran μ cd L e g r) :
    Ran μ cd L (withRegs layout e) g r := by
  unfold Ran eval
  rw [evalFrom_regs]
  exact h
end

/-- MCOPY snapshots its input. No direction, alignment or separation hypothesis. -/
def bulk (n src dst : Nat) (m : Nat → Nat) := copyMem m dst src (32*n)

theorem bulk_outside (n src dst : Nat) (m : Nat → Nat) {k : Nat}
    (h : k < dst ∨ dst + 32*n ≤ k) : bulk n src dst m k = m k := by
  unfold bulk copyMem
  rw [ite_eq_right (by omega)]

theorem bulk_copied (n src dst : Nat) (m : Nat → Nat) :
    readWords (bulk n src dst m) dst n = readWords m src n := by
  suffices ∀ (k i : Nat), i + 32*k ≤ 32*n →
      readWords (bulk n src dst m) (dst+i) k = readWords m (src+i) k from this n 0 (by omega)
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro i h
    rw [readWords,readWords,Nat.add_assoc,Nat.add_assoc src,ih _ (by omega)]
    apply congrArg (fun a => a :: _)
    unfold loadWord
    rw [bytesAt_congr (f := bulk n src dst m) (g := m) 32 (dst+i) (src+i) (by
      intro j hj
      simp only [bulk,copyMem,ite_eq_left (show dst ≤ dst+i+j ∧ dst+i+j < dst+32*n by constructor <;> omega)]
      rw [show src + (dst+i+j-dst) = src+i+j by omega])]

def move : Nat → Nat → Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _, m => m
  | n+1, src, dst, m => move n (src+32) (dst+32) (storeWord m dst (loadWord m src))

theorem outside (n src dst : Nat) (m : Nat → Nat) {k : Nat}
    (h : k < dst ∨ dst + 32*n ≤ k) : move n src dst m k = m k := by
  induction n generalizing src dst m with
  | zero => rfl
  | succ n ih =>
    rw [move, ih _ _ _ (by omega), storeWord_out _ _ _ (by omega)]

theorem unchanged (n src : Nat) {m m' : Nat → Nat}
    (h : ∀ k, src ≤ k → k < src + 32*n → m' k = m k) :
    readWords m' src n = readWords m src n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    rw [readWords, readWords, loadWord_congr (g := m) (fun j hj => h _ (by omega) (by omega)),
      ih _ (fun k hk hl => h k (by omega) (by omega))]

/-- Copy down, even with overlap, or up into a disjoint range. -/
theorem copied (n src dst : Nat) (m : Nat → Nat) (h : dst ≤ src ∨ src + 32*n ≤ dst) :
    readWords (move n src dst m) dst n = readWords m src n := by
  induction n generalizing src dst m with
  | zero => rfl
  | succ n ih =>
    let m' := storeWord m dst (loadWord m src)
    have head : loadWord (move n (src+32) (dst+32) m') dst = loadWord m' dst :=
      loadWord_congr fun _ hj => outside _ _ _ _ (by omega)
    rw [move, readWords, readWords, head, ih _ _ _ (by omega),
      unchanged n (src+32) (m := m) (m' := m') (fun k hk hl => storeWord_out _ _ _ (by omega))]
    simp only [m', loadWord_store_same, Nat.mod_eq_of_lt (loadWord_lt m src)]

def body (pc : Nat) : List Instr :=
  [.jumpdest, .dup 1, .mload, .dup 3, .dup 3, .add, .mstore, .push 32,
   .add, .dup 1, .dup 4, .eq, .iszero, .push pc]

def check (c : Ctx) (pc : Nat) : Bool :=
  c.dest pc && decide (Rom.trace c (body pc) pc = some (pc+17)) &&
    decide (c.instr (pc+17) = some (.jumpi, 1)) &&
    decide (Rom.trace c [.pop,.pop,.pop] (pc+18) = some (pc+21))

variable {cd : Call} {c : Ctx} {g : List Node} {Q : Machine → Prop}

theorem block (pc src delta last : Nat) (s : List Nat) (m : Nat → Nat) :
    let d := (delta + src) % W
    let t := (32 + src) % W
    let flag := if (if last = t then 1 else 0) = 0 then 1 else 0
    Rom.Block cd c.code (body pc) (src::delta::last::s) m (pc::flag::t::delta::last::s)
      (storeWord m d (loadWord m src)) := by
  unfold body
  dsimp only
  rw [Nat.add_comm delta src]
  let v := loadWord m src
  let p := (32 + src) % W
  let m' := storeWord m ((src + delta) % W) v
  let e := if last = p then 1 else 0
  exact .cons (t := src::delta::last::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := src::src::delta::last::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := v::src::delta::last::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := delta::v::src::delta::last::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := src::delta::v::src::delta::last::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := ((src+delta)%W)::v::src::delta::last::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := src::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := 32::src::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := p::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := p::p::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := last::p::p::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := e::p::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := (if e = 0 then 1 else 0)::p::delta::last::s) (n := m') (fun _ _ => rfl) <|
    .cons (t := pc::(if e = 0 then 1 else 0)::p::delta::last::s) (n := m') (fun _ _ => rfl) .nil

theorem back (hc : CtxOk g c) (hq : Back cd c.code Q) {pc : Nat} (ok : check c pc = true)
    (n src dst delta : Nat) (s : List Nat) (m : Nat → Nat)
    (hs : src + 32*(n+1) < W) (hd : dst + 32*(n+1) < W)
    (shift : (delta+src)%W = dst)
    (k : Q ⟨pc+21, s, move (n+1) src dst m⟩) :
    Q ⟨pc, src::delta::(src+32*(n+1))::s, m⟩ := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨dest, steps⟩, jump⟩, pops⟩ := ok
  induction n generalizing src dst m with
  | zero =>
    refine (block pc src delta _ s m).back hc hq steps ?_
    rw [shift, Nat.mod_eq_of_lt (show 32+src < W by omega), Nat.add_comm 32 src]
    simp only [Nat.zero_add, Nat.mul_one, ite_true, ite_eq_right (show 1 ≠ (0:Nat) by decide)]
    refine hq _ _ (by rw [step, instr_decode hc jump]; rfl) ?_
    have tail : Rom.Block cd c.code [.pop,.pop,.pop] ((src+32)::delta::(src+32)::s)
        (storeWord m dst (loadWord m src)) s (storeWord m dst (loadWord m src)) := by
      exact .cons (t := delta::(src+32)::s) (n := storeWord m dst (loadWord m src)) (fun _ _ => rfl) <|
        .cons (t := (src+32)::s) (n := storeWord m dst (loadWord m src)) (fun _ _ => rfl) <|
        .cons (t := s) (n := storeWord m dst (loadWord m src)) (fun _ _ => rfl) .nil
    exact tail.back hc hq pops k
  | succ n ih =>
    have shift' : (delta+(src+32))%W = dst+32 := by
      rw [← Nat.add_assoc, ← Nat.mod_add_mod, shift, Nat.mod_eq_of_lt (show dst+32 < W by omega)]
    refine (block pc src delta _ s m).back hc hq steps ?_
    rw [shift, Nat.mod_eq_of_lt (show 32+src < W by omega), Nat.add_comm 32 src,
      ite_eq_right (show src + 32*(n+1+1) ≠ src + 32 by omega), ite_eq_left rfl]
    rw [show src + 32*(n+1+1) = src+32 + 32*(n+1) by omega]
    apply hq _ _ _ (ih (src+32) (dst+32) (storeWord m dst (loadWord m src))
      (by omega) (by omega) shift' k)
    simp only [step, instr_decode hc jump, execI, dest_sound hc dest, ite_true,
      ite_eq_right (show 1 ≠ (0:Nat) by decide)]

/-- The private scratch slots of this calling convention. -/
def saved (m : Nat → Nat) (src dst len : Nat) :=
  storeWord (storeWord (storeWord m 448 len) 480 dst) 512 src

def setup : List Instr :=
  [.jumpdest,.swap 3,.push 448,.mstore,.push 480,.mstore,.push 512,.mstore,
   .push 512,.mload,.push 448,.mload,.add,.push 512,.mload,.push 480,.mload,
   .sub,.push 512,.mload]

def routine (c : Ctx) (pc : Nat) : Bool :=
  c.dest pc && decide (Rom.trace c setup pc = some (pc+36)) &&
    check c (pc+36) && decide (c.instr (pc+57) = some (.jump,1))

theorem enter (ret src dst len : Nat) (s : List Nat) (m : Nat → Nat)
    (hs : src+len < W) (hd : dst+len < W) :
    Rom.Block cd c.code setup (ret::dst::src::len::s) m
      (src::(dst+W-src)%W::(src+len)::ret::s) (saved m src dst len) := by
  let a := storeWord m 448 len
  let b := storeWord a 480 dst
  let d := storeWord b 512 src
  have x : loadWord d 512 = src := by
    rw [loadWord_store_same, Nat.mod_eq_of_lt (by omega)]
  have y : loadWord d 480 = dst := by
    rw [loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_same, Nat.mod_eq_of_lt (by omega)]
  have z : loadWord d 448 = len := by
    rw [loadWord_store_other _ _ rfl rfl (by decide), loadWord_store_other _ _ rfl rfl (by decide),
      loadWord_store_same, Nat.mod_eq_of_lt (by omega)]
  let t := ret::s
  let u := (src+len)::t
  let v := (dst+W-src)%W::u
  exact .cons (t := ret::dst::src::len::s) (n := m) (fun _ _ => rfl) <|
    .cons (t := len::dst::src::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := 448::len::dst::src::t) (n := m) (fun _ _ => rfl) <|
    .cons (t := dst::src::t) (n := a) (fun _ _ => rfl) <|
    .cons (t := 480::dst::src::t) (n := a) (fun _ _ => rfl) <|
    .cons (t := src::t) (n := b) (fun _ _ => rfl) <|
    .cons (t := 512::src::t) (n := b) (fun _ _ => rfl) <|
    .cons (t := t) (n := d) (fun _ _ => rfl) <|
    .cons (t := 512::t) (n := d) (fun _ _ => rfl) <|
    .cons (t := src::t) (n := d) (fun _ _ => by simp only [execI, x]) <|
    .cons (t := 448::src::t) (n := d) (fun _ _ => rfl) <|
    .cons (t := len::src::t) (n := d) (fun _ _ => by simp only [execI, z]) <|
    .cons (t := u) (n := d) (fun _ _ => by simp only [execI, u, Nat.add_comm len src, Nat.mod_eq_of_lt hs]) <|
    .cons (t := 512::u) (n := d) (fun _ _ => rfl) <|
    .cons (t := src::u) (n := d) (fun _ _ => by simp only [execI, x]) <|
    .cons (t := 480::src::u) (n := d) (fun _ _ => rfl) <|
    .cons (t := dst::src::u) (n := d) (fun _ _ => by simp only [execI, y]) <|
    .cons (t := v) (n := d) (fun _ _ => rfl) <|
    .cons (t := 512::v) (n := d) (fun _ _ => rfl) <|
    .cons (t := src::v) (n := d) (fun _ _ => by simp only [execI, x]) .nil

/-- A call for a nonempty range, including the length word of an
    otherwise empty array. The continuation gets the initial stack tail,
    the original words, and the exact frame outside the two write ranges. -/
theorem call (hc : CtxOk g c) (hq : Back cd c.code Q) {pc ret : Nat}
    (ok : routine c pc = true) (hr : c.dest ret = true)
    (n src dst : Nat) (s : List Nat) (m : Nat → Nat)
    (hs : src + 32*(n+1) < W) (hd : dst + 32*(n+1) < W)
    (scratch : 544 ≤ src) (direction : dst ≤ src ∨ src + 32*(n+1) ≤ dst)
    (k : ∀ m', readWords m' dst (n+1) = readWords m src (n+1) →
      (∀ i, (i < 448 ∨ 544 ≤ i) → (i < dst ∨ dst + 32*(n+1) ≤ i) → m' i = m i) →
      Q ⟨ret,s,m'⟩) : Q ⟨pc,ret::dst::src::32*(n+1)::s,m⟩ := by
  simp only [routine, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_, setupOk⟩, loopOk⟩, jump⟩ := ok
  have shift : ((dst+W-src)%W + src)%W = dst := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine (enter ret src dst _ s m hs hd).back hc hq setupOk ?_
  refine back hc hq loopOk n src dst _ _ _ hs hd shift ?_
  let a := saved m src dst (32*(n+1))
  have keep : ∀ i, i < 448 ∨ 544 ≤ i → a i = m i := by
    intro i hi
    unfold a saved
    rw [storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega), storeWord_out _ _ _ (by omega)]
  apply hq _ _ _ (k (move (n+1) src dst a) (by
    rw [copied _ _ _ _ direction, unchanged _ _ (m := m) (fun i hi _ => keep i (by omega))])
    (fun i hi ho => (outside _ _ _ _ ho).trans (keep i hi)))
  change step cd c.code ⟨pc+57,ret::s,move (n+1) src dst a⟩ = _
  simp only [step, instr_decode hc jump, execI, dest_sound hc hr, ite_true]

end Adder.Kernel.WordCopy
