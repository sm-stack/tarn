import Tarn.Proof.CountedReturn

namespace Tarn.Kernel.DynamicReturn

open CountedReturn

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

theorem length_words (m : Nat → Nat) (o n : Nat) : (readWords m o n).length = n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => simp [readWords,ih]

end Tarn.Kernel.DynamicReturn
