/-
Soundness of the checker: if every segment of a check is accepted, running the
bytecode returns the values of the kernel's output nodes, on every calldata.
-/
import Adder.Check

namespace Adder

-- Lean 4.36 derives this through Nat ordering, which uses Classical.choice.
-- Keep equality proofs in Adder constructive by using Nat.beq directly.
scoped instance (priority := high) : LawfulBEq Nat where
  rfl := Nat.beq_refl _
  eq_of_beq := Nat.eq_of_beq_eq_true

/-- What the soundness of the checks asks of a kernel's modulus: that it is
    above zero and that it is a word. Nothing asks that it be prime. -/
class Modulus (μ : Nat) : Prop where
  pos : 0 < μ
  lt : μ < W

/-- For the reader of `Lang.lean`'s kernels (`Expr.lean`): written as a
    function, what its bodies compute is their loops. -/
instance : CoeFun Loops (fun _ => Nat → Nat → List Nat → List Nat) := ⟨Loops.turned⟩

theorem nth_map_at (f : Nat → Nat) : ∀ (ds : List Nat) (d : Nat), d < ds.length → nth (ds.map f) d = f (nth ds d)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ds, d + 1, h => nth_map_at f ds d (by simpa using h)

end Adder

namespace Adder.Kernel

variable {μ : Nat}

/-! ### Bytes and words

Memory and a call's data are bytes; the checker's tags are about words at
offsets that are multiples of 32. These say what a word read is after a
word or a stretch of code is written, and that the bytes of whole words
are the words' bytes. -/

theorem beNat_append (l : List Nat) (b : Nat) : ∀ acc, beNat (l ++ [b]) acc = beNat l acc * 256 + b := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih => intro acc; simp [beNat, ih]

theorem beNat_lt : ∀ (l : List Nat) (acc k : Nat), (∀ b ∈ l, b < 256) → acc < 256 ^ k →
    beNat l acc < 256 ^ (k + l.length)
  | [], acc, k, _, h => by simpa [beNat] using h
  | b :: l, acc, k, hb, h => by
      have hb0 : b < 256 := hb b (by simp)
      have hstep : acc * 256 + b < 256 ^ (k + 1) := by
        rw [Nat.pow_succ]
        generalize 256 ^ k = X at h
        omega
      have ih := beNat_lt l (acc * 256 + b) (k + 1) (fun x hx => hb x (by simp [hx])) hstep
      have e : k + 1 + l.length = k + (b :: l).length := by simp; omega
      rw [← e]
      exact ih

theorem bytesAt_length (f : Nat → Nat) : ∀ (n o : Nat), (bytesAt f o n).length = n
  | 0, _ => rfl
  | n + 1, o => by simp [bytesAt, bytesAt_length f n (o + 1)]

theorem bytesAt_lt (f : Nat → Nat) : ∀ (n o b : Nat), b ∈ bytesAt f o n → b < 256
  | 0, _, _, h => by simp [bytesAt] at h
  | n + 1, o, b, h => by
      simp only [bytesAt, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact bytesAt_lt f n (o + 1) b h

/-- A word read from bytes is a word. -/
theorem loadWord_lt (f : Nat → Nat) (o : Nat) : loadWord f o < W := by
  have h := beNat_lt (bytesAt f o 32) 0 0 (fun b hb => bytesAt_lt f 32 o b hb) (by decide)
  rw [bytesAt_length] at h
  have e : 256 ^ (0 + 32) = W := by decide
  rw [← e]
  exact h

/-- A word of a call's data is a word: what the theorems here once took as
    a hypothesis of the call. -/
theorem _root_.Adder.Call.word_lt (cd : Call) (o : Nat) : cd o < W := loadWord_lt cd.data o

/-- Bytes read are the same where what is read there is the same byte. -/
theorem bytesAt_congr {f g : Nat → Nat} : ∀ (n o o' : Nat), (∀ i, i < n → f (o + i) % 256 = g (o' + i) % 256) →
    bytesAt f o n = bytesAt g o' n
  | 0, _, _, _ => rfl
  | n + 1, o, o', h => by
      have h0 := h 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih := bytesAt_congr n (o + 1) (o' + 1) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show o + (i + 1) = o + 1 + i by omega, show o' + (i + 1) = o' + 1 + i by omega] at this)
      simp only [bytesAt, h0, ih]

theorem bytesAt_add (f : Nat → Nat) : ∀ (a b o : Nat), bytesAt f o (a + b) = bytesAt f o a ++ bytesAt f (o + a) b
  | 0, b, o => by simp [bytesAt]
  | a + 1, b, o => by
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [bytesAt, List.cons_append]
      rw [bytesAt_add f a b (o + 1), show o + 1 + a = o + (a + 1) by omega]

/-- The first bytes of a longer read. -/
theorem bytesAt_take (f : Nat → Nat) (o : Nat) {len m : Nat} (h : len ≤ m) :
    (bytesAt f o m).take len = bytesAt f o len := by
  obtain ⟨d, rfl⟩ : ∃ d, m = len + d := ⟨m - len, by omega⟩
  rw [bytesAt_add]
  exact List.take_left' (bytesAt_length f len o)

/-- Bytes read where the bytes of a list lie are the list's. -/
theorem bytesAt_list (f : Nat → Nat) : ∀ (l : List Nat) (o : Nat), (∀ i, i < l.length → f (o + i) = l.getD i 0) →
    bytesAt f o l.length = l.map (· % 256)
  | [], _, _ => rfl
  | a :: l, o, h => by
      have h0 : f o = a := by simpa using h 0 (by simp)
      have ih := bytesAt_list f l (o + 1) (fun i hi => by
        have := h (i + 1) (by simp; omega)
        rw [show o + (i + 1) = o + 1 + i by omega] at this
        simpa using this)
      simp only [List.length_cons, bytesAt, h0, ih, List.map_cons]

theorem bytesRev_length : ∀ (n v : Nat), (bytesRev n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [bytesRev, bytesRev_length n (v / 256)]

theorem bytesRev_lt : ∀ (n v b : Nat), b ∈ bytesRev n v → b < 256
  | 0, _, _, h => by simp [bytesRev] at h
  | n + 1, v, b, h => by
      simp only [bytesRev, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact bytesRev_lt n (v / 256) b h

theorem bytesOf_length (n v : Nat) : (bytesOf n v).length = n := by simp [bytesOf, bytesRev_length]

theorem bytesOf_lt (n v b : Nat) (h : b ∈ bytesOf n v) : b < 256 :=
  bytesRev_lt n v b (by simpa [bytesOf] using h)

/-- A number within one more byte: its last byte under the rest. Proved by
    hand: core's `Nat.mod_mul` rests on `Classical.choice`. -/
theorem mod_byte (v n : Nat) : (v / 256) % 256 ^ n * 256 + v % 256 = v % 256 ^ (n + 1) := by
  have hX : 0 < 256 ^ n := Nat.pow_pos (by decide)
  rw [Nat.pow_succ, Nat.mul_comm (256 ^ n) 256]
  generalize 256 ^ n = X at *
  have hlt : (v / 256) % X < X := Nat.mod_lt _ hX
  have e2 := Nat.div_add_mod (v / 256) X
  have hv : v = ((v / 256) % X * 256 + v % 256) + 256 * X * (v / 256 / X) := by
    have : 256 * X * (v / 256 / X) = 256 * (X * (v / 256 / X)) := Nat.mul_assoc _ _ _
    omega
  have hA : (v / 256) % X * 256 + v % 256 < 256 * X := by omega
  have key := Nat.add_mul_mod_self_left ((v / 256) % X * 256 + v % 256) (256 * X) (v / 256 / X)
  rw [← hv, Nat.mod_eq_of_lt hA] at key
  exact key.symm

/-- The bytes of a number, read back, are the number within that many bytes. -/
theorem beNat_bytesOf : ∀ (n v : Nat), beNat (bytesOf n v) 0 = v % 256 ^ n
  | 0, v => by simp [bytesOf, bytesRev, beNat, Nat.mod_one]
  | n + 1, v => by
      have ih := beNat_bytesOf n (v / 256)
      simp only [bytesOf] at ih
      simp only [bytesOf, bytesRev, List.reverse_cons]
      rw [beNat_append, ih, mod_byte]

/-- The number some bytes make, written out again, is the bytes. -/
theorem bytesRev_beNat : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → bytesRev l.length (beNat l.reverse 0) = l
  | [], _ => rfl
  | a :: l, h => by
      have ha : a < 256 := h a (by simp)
      have ih := bytesRev_beNat l (fun b hb => h b (by simp [hb]))
      simp only [List.reverse_cons, List.length_cons, beNat_append, bytesRev]
      rw [show (beNat l.reverse 0 * 256 + a) % 256 = a by omega,
        show (beNat l.reverse 0 * 256 + a) / 256 = beNat l.reverse 0 by omega, ih]

theorem bytesOf_beNat (l : List Nat) (h : ∀ b ∈ l, b < 256) : bytesOf l.length (beNat l 0) = l := by
  have := bytesRev_beNat l.reverse (fun b hb => h b (by simpa using hb))
  simp only [List.length_reverse, List.reverse_reverse] at this
  simp [bytesOf, this]

/-- The 32 bytes at an offset are the bytes of the word read there. -/
theorem bytesAt_word (f : Nat → Nat) (o : Nat) : bytesAt f o 32 = bytesOf 32 (loadWord f o) := by
  have := bytesOf_beNat (bytesAt f o 32) (fun b hb => bytesAt_lt f 32 o b hb)
  rw [bytesAt_length] at this
  exact this.symm

/-- The bytes of whole words of memory are the words' bytes. -/
theorem bytesAt_words (mem : Nat → Nat) : ∀ (n o : Nat), bytesAt mem o (32 * n) = wordsBytes (readWords mem o n)
  | 0, _ => rfl
  | n + 1, o => by
      rw [show 32 * (n + 1) = 32 + 32 * n by omega, bytesAt_add, bytesAt_words mem n (o + 32), bytesAt_word]
      rfl

theorem bytesRev_getElem : ∀ (len n i : Nat) (h : i < (bytesRev len n).length),
    (bytesRev len n)[i] = n / 256 ^ i % 256
  | 0, _, _, h => by simp [bytesRev] at h
  | len + 1, n, 0, _ => by simp [bytesRev]
  | len + 1, n, i + 1, h => by
      simp only [bytesRev, List.getElem_cons_succ]
      rw [bytesRev_getElem len (n / 256) i, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The bytes of a word as the kernel's hash takes them are the bytes the
    machine stores. -/
theorem wordBytes_eq (n : Nat) : wordBytes n = bytesOf 32 n := by
  apply List.ext_getElem
  · simp [wordBytes, bytesOf_length]
  · intro i h1 h2
    simp only [wordBytes, List.length_map, List.length_range] at h1
    simp only [wordBytes, bytesOf, List.getElem_map, List.getElem_range, List.getElem_reverse]
    rw [bytesRev_getElem]
    simp only [bytesRev_length]

theorem flatMap_wordBytes : ∀ (ws : List Nat), ws.flatMap wordBytes = wordsBytes ws
  | [] => rfl
  | w :: ws => by simp [wordsBytes, wordBytes_eq, flatMap_wordBytes ws]

theorem getD_of_lt (l : List Nat) {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem getD_of_ge (l : List Nat) {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem bytesAt_getD (f : Nat → Nat)
 : ∀ (n o j : Nat), j < n → (bytesAt f o n).getD j 0 = f (o + j) % 256
  | 0, _, _, h => by omega
  | n + 1, o, 0, _ => by simp [bytesAt]
  | n + 1, o, j + 1, h => by
      simp only [bytesAt, List.getD_cons_succ]
      rw [bytesAt_getD f n (o + 1) j (by omega), show o + 1 + j = o + (j + 1) by omega]

/-- Bytes read are a stretch of a list where each is the list's byte there. -/
theorem bytesAt_cut (f : Nat → Nat) (l : List Nat) : ∀ (n o s : Nat), s + n ≤ l.length →
    (∀ j, j < n → f (o + j) % 256 = l.getD (s + j) 0) → bytesAt f o n = (l.drop s).take n
  | 0, _, _, _, _ => by simp [bytesAt]
  | n + 1, o, s, hl, h => by
      have h0 := h 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih := bytesAt_cut f l n (o + 1) (s + 1) (by omega) (fun j hj => by
        have := h (j + 1) (by omega)
        rwa [show o + (j + 1) = o + 1 + j by omega, show s + (j + 1) = s + 1 + j by omega] at this)
      have hs : s < l.length := by omega
      rw [List.drop_eq_getElem_cons hs, List.take_succ_cons]
      simp only [bytesAt, h0, ih]
      rw [getD_of_lt l hs]

/-- A byte of a word's 32 is a byte. -/
theorem getD_bytesOf_mod (v j : Nat) : (bytesOf 32 v).getD j 0 % 256 = (bytesOf 32 v).getD j 0 := by
  by_cases hj : j < (bytesOf 32 v).length
  · rw [getD_of_lt _ hj]
    exact Nat.mod_eq_of_lt (bytesOf_lt 32 v _ (List.getElem_mem hj))
  · rw [getD_of_ge _ (by omega)]

/-- The word read where each byte is the byte of a word's 32. -/
theorem loadWord_of_bytes (f : Nat → Nat) (o : Nat) {v : Nat} (hv : v < W)
    (h : ∀ j, j < 32 → f (o + j) % 256 = (bytesOf 32 v).getD j 0) : loadWord f o = v := by
  have hb := bytesAt_cut f (bytesOf 32 v) 32 o 0 (by simp [bytesOf_length]) (fun j hj => by simpa using h j hj)
  have e : 256 ^ 32 = W := by decide
  rw [List.drop_zero, List.take_of_length_le (by simp [bytesOf_length])] at hb
  rw [loadWord, hb, beNat_bytesOf, e, Nat.mod_eq_of_lt hv]

/-- A byte of the word read at an offset is the byte there. -/
theorem getD_loadWord (f : Nat → Nat) (o : Nat) {j : Nat} (hj : j < 32) :
    (bytesOf 32 (loadWord f o)).getD j 0 = f (o + j) % 256 := by
  rw [← bytesAt_word, bytesAt_getD f 32 o j hj]

/-- The last byte of a word's 32 is its low byte. -/
theorem getD_bytesOf_last (v : Nat) : (bytesOf 32 v).getD 31 0 = v % 256 := by
  have h : (31 : Nat) < (bytesOf 32 v).length := by simp [bytesOf_length]
  rw [getD_of_lt _ h]
  simp only [bytesOf, List.getElem_reverse]
  rw [bytesRev_getElem]
  simp [bytesRev_length]

theorem storeWord_in (mem : Nat → Nat) (o v : Nat) {k : Nat} (h1 : o ≤ k) (h2 : k < o + 32) :
    storeWord mem o v k = (bytesOf 32 v).getD (k - o) 0 := by
  simp only [storeWord]
  rw [if_pos ⟨h1, h2⟩]

theorem storeWord_out (mem : Nat → Nat) (o v : Nat) {k : Nat} (h : k < o ∨ o + 32 ≤ k) :
    storeWord mem o v k = mem k := by
  simp only [storeWord]
  rw [if_neg (by omega)]

/-- Words read are the same where the bytes read are. -/
theorem loadWord_congr {f g : Nat → Nat} {o : Nat} (h : ∀ j, j < 32 → f (o + j) = g (o + j)) :
    loadWord f o = loadWord g o := by
  unfold loadWord
  rw [bytesAt_congr 32 o o (fun i hi => by rw [h i hi])]

/-- A word stored is the word read there, within 32 bytes. -/

theorem loadWord_store_same (mem : Nat → Nat) (o v : Nat) : loadWord (storeWord mem o v) o = v % W := by
  have hb := bytesAt_list (storeWord mem o v) (bytesOf 32 v) o (fun i hi => by
    rw [bytesOf_length] at hi
    simp only [storeWord]
    rw [if_pos ⟨by omega, by omega⟩, show o + i - o = i by omega])
  rw [bytesOf_length] at hb
  have hid : (bytesOf 32 v).map (· % 256) = bytesOf 32 v := by
    have := List.map_congr_left (l := bytesOf 32 v) (f := (· % 256)) (g := id)
      (fun b hb => Nat.mod_eq_of_lt (bytesOf_lt 32 v b hb))
    simpa using this
  have e : 256 ^ 32 = W := by decide
  rw [loadWord, hb, hid, beNat_bytesOf, e]

/-- A word stored at one multiple of 32 leaves the word at another. -/
theorem loadWord_store_other (mem : Nat → Nat) {o k : Nat} (v : Nat) (ho : o % 32 = 0) (hk : k % 32 = 0)
    (hne : k ≠ o) : loadWord (storeWord mem o v) k = loadWord mem k := by
  unfold loadWord
  rw [bytesAt_congr 32 k k]
  intro i hi
  simp only [storeWord]
  rw [if_neg (by omega)]

/-- Code copied leaves the words outside where it lands. -/
theorem loadWord_copy_other (code : List Nat) (off : Nat) {dest len k : Nat} (mem : Nat → Nat)
    (h : k + 32 ≤ dest ∨ dest + len ≤ k) : loadWord (copyCode code off dest len mem) k = loadWord mem k := by
  unfold loadWord
  rw [bytesAt_congr 32 k k]
  intro i hi
  simp only [copyCode]
  rw [if_neg (by omega)]

theorem getD_drop : ∀ (n : Nat) (l : List Nat) (i : Nat), (drop n l).getD i 0 = l.getD (n + i) 0
  | 0, l, i => by simp [drop]
  | n + 1, [], i => by simp [drop]
  | n + 1, a :: l, i => by
      simp only [drop]
      rw [getD_drop n l i, show n + 1 + i = (n + i) + 1 by omega]
      simp

theorem drop_drop : ∀ (a b : Nat) (l : List Nat), drop a (drop b l) = drop (b + a) l
  | a, 0, l => by simp [drop]
  | a, b + 1, [] => by cases a <;> simp [drop]
  | a, b + 1, x :: l => by
      rw [show b + 1 + a = (b + a) + 1 by omega]
      simp only [drop]
      exact drop_drop a b l

/-- A word of code copied is the word the checker reads from the code. -/
theorem loadWord_copy_same (code : List Nat) (off dest : Nat) (mem : Nat → Nat) :
    loadWord (copyCode code off dest 32 mem) dest = loadWord (fun k => (drop off code).getD k 0) 0 := by
  unfold loadWord
  rw [bytesAt_congr 32 dest 0]
  intro i hi
  simp only [copyCode]
  rw [if_pos ⟨by omega, by omega⟩, getD_drop, Nat.mod_mod]
  congr 2
  omega

/-- Code copied is its first word copied, then the rest. -/
theorem copyCode_split (code : List Nat) (off dest m : Nat) (mem : Nat → Nat) :
    copyCode code off dest (32 + m) mem = copyCode code (off + 32) (dest + 32) m (copyCode code off dest 32 mem) := by
  funext k
  simp only [copyCode]
  -- By where `k` lies, and not by the conditions: `omega` on the negation
  -- of a conjunction rests on `Classical.choice`.
  rcases Nat.lt_or_ge k dest with h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rcases Nat.lt_or_ge k (dest + 32) with h' | h'
    · rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    · rcases Nat.lt_or_ge k (dest + 32 + m) with h'' | h''
      · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
        congr 2
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]


/-- The test of an access: node `x` is below the number of entries of
    array node `a`, and node `t`, if there is one, is not zero. -/
def passes (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (x a : Nat) (t : Option Nat) : Bool :=
  (match t with
    | none => true
    | some tt => den μ cd L env g tt != 0) &&
    decide (den μ cd L env g x < (aden μ cd L env g a).length)

/-- What a tag promises about the word it labels. -/
def TagOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : Tag → Nat → Prop
  | .lit c, v => v = c
  | .val i b, v => v % μ = den μ cd L env g i ∧ v ≤ b
  | .is i, v => v = den μ cd L env g i ∧ v < W
  | .word o, v => v = cd o
  | .exact k, v => v = env k ∧ v < W
  | .pos k, v => v = env k ∧ v < W ∧ 0 < v
  | .pred k, v => v + 1 = env k ∧ env k < W
  | .slot k mask scale base, v => v = base + scale * Nat.land (env k) mask ∧ base + scale * mask < W
  | .base k off lo hi, v => v = env k + off ∧ lo ≤ env k ∧ env k < hi ∧ hi + off ≤ W
  | .way s ds, v => 0 < ds.length ∧ v = nth ds (min (den μ cd L env g s) (ds.length - 1)) ∧ v < W
  | .addr j, v => v = env.base j ∧ v < W
  | .len a, v => v = (aden μ cd L env g a).length ∧ v < W
  | .off x, v => v = 32 * den μ cd L env g x % W
  | .size a, v => v = 32 * (aden μ cd L env g a).length % W
  | .entry j x, v => v = (env.base j + 32 * den μ cd L env g x) % W
  | .inside x a t, v => v = if passes μ cd L env g x a t = true then 1 else 0
  | .guarded j x a t, v =>
    v = (if passes μ cd L env g x a t = true then env.base j + 32 * den μ cd L env g x else 0) ∧ v < W
  | .masked x a t y, v => v = (if passes μ cd L env g x a t = true then den μ cd L env g y else 0) ∧ v < W
  | .arr _, _ => False
  | .any, v => v < W
  | .kept i, v => v = env.kept i ∧ v < W

/-- Two lists related item by item. -/
def Rel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel R as bs
  | _, _ => False

theorem rel_nth? {α β : Type} {R : α → β → Prop} :
    ∀ (ts : List α) (st : List β) (k : Nat) (t : α),
      Rel R ts st → nth? ts k = some t → ∃ v, nth? st k = some v ∧ R t v
  | [], _, _, _, _, h => by simp [nth?] at h
  | _ :: _, [], _, _, hr, _ => by simp [Rel] at hr
  | a :: _, b :: _, 0, t, hr, h => by
      have : a = t := by simpa [nth?] using h
      subst this
      exact ⟨b, rfl, hr.1⟩
  | _ :: ts, _ :: st, k + 1, t, hr, h => by
      have h' : nth? ts k = some t := by simpa [nth?] using h
      obtain ⟨v, hv, hR⟩ := rel_nth? ts st k t hr.2 h'
      exact ⟨v, by simpa [nth?] using hv, hR⟩

theorem rel_setN {α β : Type} {R : α → β → Prop} {t : α} {v : β} (htv : R t v) :
    ∀ (ts : List α) (st : List β) (k : Nat), Rel R ts st → Rel R (setN ts k t) (setN st k v)
  | [], [], _, _ => by simp [setN, Rel]
  | [], _ :: _, _, hr => by simp [Rel] at hr
  | _ :: _, [], _, hr => by simp [Rel] at hr
  | _ :: _, _ :: _, 0, hr => by exact ⟨htv, hr.2⟩
  | _ :: ts, _ :: st, k + 1, hr => by exact ⟨hr.1, rel_setN htv ts st k hr.2⟩

theorem rel_dupN {α β : Type} {R : α → β → Prop} {j : Nat} {ts ts' : List α} {st : List β}
    (hr : Rel R ts st) (h : dupN j ts = some ts') : ∃ st', dupN j st = some st' ∧ Rel R ts' st' := by
  unfold dupN at h
  split at h
  · rename_i t ht
    obtain ⟨v, hv, hR⟩ := rel_nth? ts st _ t hr ht
    have : ts' = t :: ts := by simpa using h.symm
    subst this
    exact ⟨v :: st, by simp [dupN, hv], hR, hr⟩
  · simp at h

theorem rel_swapN {α β : Type} {R : α → β → Prop} {j : Nat} {ts ts' : List α} {st : List β}
    (hr : Rel R ts st) (h : swapN j ts = some ts') : ∃ st', swapN j st = some st' ∧ Rel R ts' st' := by
  cases ts with
  | nil => simp [swapN] at h
  | cons a tl =>
    cases st with
    | nil => simp [Rel] at hr
    | cons b sl =>
      simp only [swapN] at h
      split at h
      · rename_i t ht
        obtain ⟨v, hv, hR⟩ := rel_nth? tl sl _ t hr.2 ht
        have : ts' = t :: setN tl (j - 1) a := by simpa using h.symm
        subst this
        exact ⟨v :: setN sl (j - 1) b, by simp [swapN, hv], hR, rel_setN hr.1 tl sl _ hr.2⟩
      · simp at h

/-- What a read is told is so: the value given for a bit node is its
    value, and the one given for a parameter is the parameter. -/
def AsmOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : Option Given → Prop
  | none => True
  | some (.bit b v) => den μ cd L env g b = v
  | some (.base k v) => env k = v

/-- What the writes remembered promise of memory, read with `asm`: the word
    found at an offset is what its tag says, and the byte found at an offset
    is that byte of some word its tag says. -/
def Holds (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (asm : Option Given)
    (ws : List Seg) (mem : Nat → Nat) : Prop :=
  (∀ o t, wordTag asm ws o = some t → TagOk μ cd L env g t (loadWord mem o)) ∧
    ∀ k t i, byteTag asm ws k = some (t, i) →
      ∃ v, TagOk μ cd L env g t v ∧ mem k % 256 = (bytesOf 32 v).getD i 0

/-- What tagged memory promises: that, read with no bit's value given and
    with any bit's value that is the bit's. Bytes that no read finds are
    forgotten: the checker lets no instruction read them. So a state may
    drop writes, as a loop's head does with what a turn wrote. -/
def MemOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (ws : List Seg)
    (mem : Nat → Nat) : Prop :=
  ∀ asm, AsmOk μ cd L env g asm → Holds μ cd L env g asm ws mem

theorem mem_lookup {cd : Call} {L : Loops} {env : Env} {g : List Node} :
    ∀ (mt : List Seg) (mem : Nat → Nat) (k : Nat) (t : Tag),
      MemOk μ cd L env g mt mem → lookupWord mt k = some t → TagOk μ cd L env g t (loadWord mem k) :=
  fun _ _ k t h hl => (h none trivial).1 k t hl

theorem memOk_nil' {cd : Call} {L : Loops} {env : Env} {g : List Node} (mem : Nat → Nat) :
    MemOk μ cd L env g [] mem :=
  fun _ _ => ⟨fun _ _ h => by simp [wordTag] at h, fun _ _ _ h => by simp [byteTag] at h⟩

/-- Outside a stretch, by cases and not by `omega`, which would prove it
    from the negation with `Classical.choice`. -/
theorem outside {a n k : Nat} (h : ¬(a ≤ k ∧ k < a + n)) : k < a ∨ a + n ≤ k := by
  rcases Nat.lt_or_ge k a with h1 | h1
  · exact Or.inl h1
  · rcases Nat.lt_or_ge k (a + n) with h2 | h2
    · exact absurd ⟨h1, h2⟩ h
    · exact Or.inr h2

/-- A write that was made where it is known to lie:
 the bytes there are the
    word's, and the rest of memory is as it was. -/
theorem holds_here {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    {ws : List Seg} {mem mem' : Nat → Nat} {w : Seg} {a v : Nat}
    (hr : w.place.reach asm = .here a) (hv : TagOk μ cd L env g w.tag v)
    (hin : ∀ k, a ≤ k → k < a + w.len → mem' k % 256 = (bytesOf 32 v).getD (w.start + (k - a)) 0)
    (hout : ∀ k, (k < a ∨ a + w.len ≤ k) → mem' k = mem k)
    (hw : w.len = 32 → w.start = 0 → v < W)
    (h : Holds μ cd L env g asm ws mem) : Holds μ cd L env g asm (w :: ws) mem' := by
  constructor
  · intro o t ht
    simp only [wordTag, hr] at ht
    split at ht
    · rename_i hc
      obtain ⟨rfl, hl, hs⟩ := hc
      cases ht
      have : loadWord mem' a = v := loadWord_of_bytes mem' a (hw hl hs) (fun j hj => by
        have := hin (a + j) (by omega) (by omega)
        rwa [hs, show a + j - a = j by omega, Nat.zero_add] at this)
      rw [this]
      exact hv
    · rename_i hne
      clear hne
      split at ht
      · rename_i hd
        have := h.1 o t ht
        rwa [loadWord_congr (f := mem') (g := mem) (fun j hj => hout (o + j) (by omega))]
      · cases ht
  · intro k t i ht
    simp only [byteTag, hr] at ht
    split at ht
    · rename_i hk
      cases ht
      exact ⟨v, hv, hin k hk.1 hk.2⟩
    · rename_i hk
      obtain ⟨v', hv', hb⟩ := h.2 k t i ht
      exact ⟨v', hv', by rw [hout k (outside hk)]; exact hb⟩

/-- A write that may have been made at a place: nothing is read there, and
    the rest of memory is as it was. -/
theorem holds_maybe {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    {ws : List Seg} {mem mem' : Nat → Nat} {w : Seg} {a : Nat}
    (hr : w.place.reach asm = .maybe a) (hout : ∀ k, (k < a ∨ a + w.len ≤ k) → mem' k = mem k)
    (h : Holds μ cd L env g asm ws mem) : Holds μ cd L env g asm (w :: ws) mem' := by
  constructor
  · intro o t ht
    simp only [wordTag, hr] at ht
    split at ht
    · have := h.1 o t ht
      rwa [loadWord_congr (f := mem') (g := mem) (fun j hj => hout (o + j) (by omega))]
    · cases ht
  · intro k t i ht
    simp only [byteTag, hr] at ht
    split at ht
    · cases ht
    · rename_i hk
      obtain ⟨v', hv', hb⟩ := h.2 k t i ht
      exact ⟨v', hv', by rw [hout k (outside hk)]; exact hb⟩

/-- A write that was made somewhere at or above an offset: nothing is read
    from there on, and memory below is as it was. -/
theorem holds_above {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    {ws : List Seg} {mem mem' : Nat → Nat} {w : Seg} {a : Nat}
    (hr : w.place.reach asm = .above a) (hout : ∀ k, k < a → mem' k = mem k)
    (h : Holds μ cd L env g asm ws mem) : Holds μ cd L env g asm (w :: ws) mem' := by
  constructor
  · intro o t ht
    simp only [wordTag, hr] at ht
    split at ht
    · have := h.1 o t ht
      rwa [loadWord_congr (f := mem') (g := mem) (fun j hj => hout (o + j) (by omega))]
    · cases ht
  · intro k t i ht
    simp only [byteTag, hr] at ht
    split at ht
    · rename_i hk
      obtain ⟨v', hv', hb⟩ := h.2 k t i ht
      exact ⟨v', hv', by rw [hout k hk]; exact hb⟩
    · cases ht

/-- A write that was not made. -/
theorem holds_absent {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    {ws : List Seg} {mem : Nat → Nat} {w : Seg} (hr : w.place.reach asm = .absent)
    (h : Holds μ cd L env g asm ws mem) : Holds μ cd L env g asm (w :: ws) mem := by
  constructor
  · intro o t ht
    simp only [wordTag, hr] at ht
    exact h.1 o t ht
  · intro k t i ht
    simp only [byteTag, hr] at ht
    exact h.2 k t i ht

/-- A word that memory holds at an offset, remembered as a write there. -/
theorem holds_same {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    {ws : List Seg} {mem : Nat → Nat} {a : Nat} {t : Tag} (hv : TagOk μ cd L env g t (loadWord mem a))
    (h : Holds μ cd L env g asm ws mem) : Holds μ cd L env g asm (Seg.word a t :: ws) mem :=
  holds_here (w := Seg.word a t) (a := a) rfl hv
    (fun k h1 h2 => by
      have h2' : k < a + 32 := h2
      rw [Nat.zero_add, getD_loadWord mem a (by omega : k - a < 32), show a + (k - a) = k by omega])
    (fun _ _ => rfl) (fun _ _ => loadWord_lt mem a) h

/-- A word stored, remembered as a write. -/
theorem holds_store {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    {ws : List Seg} {mem : Nat → Nat} {o : Nat} {t : Tag} {v : Nat} (hlt : v < W)
    (hv : TagOk μ cd L env g t v) (h : Holds μ cd L env g asm ws mem) :
    Holds μ cd L env g asm (Seg.word o t :: ws) (storeWord mem o v) :=
  holds_here (w := Seg.word o t) (a := o) rfl hv
    (fun k h1 h2 => by rw [storeWord_in mem o v h1 h2, Nat.zero_add, getD_bytesOf_mod])
    (fun k hk => storeWord_out mem o v hk) (fun _ _ => hlt) h

/-- A tagged word fits in 32 bytes where its tag's bound does. -/
theorem tagOk_lt {cd : Call} {L : Loops} {env : Env} {g : List Node} {t : Tag} {v : Nat}
    (ht : TagOk μ cd L env g t v) (hb : bnd t < W) : v < W := by
  cases t with
  | lit c => have : v = c := ht; simpa [bnd, this] using hb
  | val i b => exact Nat.lt_of_le_of_lt ht.2 (by simpa [bnd] using hb)
  | is i => exact ht.2
  | word o => have : v = cd o := ht; rw [this]; exact Call.word_lt cd o
  | exact k => exact ht.2
  | pos k => exact ht.2.1
  | pred k => have := ht.1; have := ht.2; omega
  | slot k mask scale base =>
    obtain ⟨hv, hlt⟩ := ht
    have hle : Nat.land (env k) mask ≤ mask := Nat.and_le_right
    have : scale * Nat.land (env k) mask ≤ scale * mask := Nat.mul_le_mul_left _ hle
    omega
  | base k off lo hi =>
    obtain ⟨hv, _, hlt, hfit⟩ := ht
    omega
  | way s ds => exact ht.2.2
  | addr j => exact ht.2
  | len a => exact ht.2
  | off x => have : v = _ := ht; rw [this]; exact Nat.mod_lt _ (by decide)
  | size a => have : v = _ := ht; rw [this]; exact Nat.mod_lt _ (by decide)
  | entry j x => have : v = _ := ht; rw [this]; exact Nat.mod_lt _ (by decide)
  | inside x a t =>
    have hv : v = _ := ht
    have h1 : (1 : Nat) < W := by decide
    rw [hv]; split <;> omega
  | guarded j x a t => exact ht.2
  | masked x a t y => exact ht.2
  | arr a => exact ht.elim
  | any => exact ht
  | kept i => exact ht.2

/-- A word stored at an offset, with its tag. -/
theorem memOk_cons {cd : Call} {L : Loops} {env : Env} {g : List Node} {mt : List Seg}
    {mem : Nat → Nat} {o : Nat} {t : Tag} {v : Nat} (hlt : v < W)
    (hv : TagOk μ cd L env g t v) (h : MemOk μ cd L env g mt mem) :
    MemOk μ cd L env g (Seg.word o t :: mt) (storeWord mem o v) :=
  fun asm ha => holds_store hlt hv (h asm ha)

/-- The checker's tries stand for this kernel and for the checker's code. -/
structure CtxOk (g : List Node) (c : Ctx) : Prop where
  graph : graphOk g c.graph c.nodes = true
  table : tableOk c.table c.stop c.code 0 0 = true

theorem ctx_node {g : List Node} {c : Ctx} (hc : CtxOk g c) {r : Nat} {nd : Node}
    (h : c.node r = some nd) : nodeAt g r = some nd := by
  unfold Ctx.node at h
  split at h
  · rename_i hr
    exact graph_node hc.graph hr h
  · cases h

/-- No tagged word is above the bound its tag gives. -/
theorem tag_bound {cd : Call} {L : Loops} {env : Env} {g : List Node}
    {t : Tag} {v : Nat} (ht : TagOk μ cd L env g t v) : v ≤ bnd t := by
  cases t with
  | lit k => exact Nat.le_of_eq ht
  | val i b => exact ht.2
  | is i =>
    have : v < W := ht.2
    simp only [bnd]
    omega
  | word o =>
    have hv : v = cd o := ht
    have := Call.word_lt cd o
    simp only [bnd]
    omega
  | exact k =>
    have : v < W := ht.2
    simp only [bnd]
    omega
  | pos k =>
    have : v < W := ht.2.1
    simp only [bnd]
    omega
  | pred k =>
    have h1 : v + 1 = env k := ht.1
    have h2 : env k < W := ht.2
    simp only [bnd]
    omega
  | slot k mask scale base =>
    have h1 : v = base + scale * Nat.land (env k) mask := ht.1
    have h2 : base + scale * mask < W := ht.2
    have h3 : scale * Nat.land (env k) mask ≤ scale * mask := Nat.mul_le_mul_left scale Nat.and_le_right
    simp only [bnd]
    omega
  | base k off lo hi =>
    obtain ⟨h1, _, h3, h4⟩ := ht
    simp only [bnd]
    omega
  | way s ds =>
    have : v < W := ht.2.2
    simp only [bnd]
    omega
  | addr j => have : v < W := ht.2; simp only [bnd]; omega
  | len a => have : v < W := ht.2; simp only [bnd]; omega
  | off x =>
    have hv : v = _ := ht
    have : v < W := by rw [hv]; exact Nat.mod_lt _ (by decide)
    simp only [bnd]; omega
  | size a =>
    have hv : v = _ := ht
    have : v < W := by rw [hv]; exact Nat.mod_lt _ (by decide)
    simp only [bnd]; omega
  | entry j x =>
    have hv : v = _ := ht
    have : v < W := by rw [hv]; exact Nat.mod_lt _ (by decide)
    simp only [bnd]; omega
  | inside x a t =>
    have hv : v = _ := ht
    have h1 : (1 : Nat) < W := by decide
    have : v < W := by rw [hv]; split <;> omega
    simp only [bnd]; omega
  | guarded j x a t => have : v < W := ht.2; simp only [bnd]; omega
  | masked x a t y => have : v < W := ht.2; simp only [bnd]; omega
  | arr a => exact ht.elim
  | any => have : v < W := ht; simp only [bnd]; omega
  | kept i => have : v < W := ht.2; simp only [bnd]; omega

/-- A word tagged as exactly a node is that node's value, and below 2^256. -/
theorem exactIs_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {t : Tag} {v x : Nat} (ht : TagOk μ cd L env g t v) (h : exactIs μ c t x = true) :
    v = den μ cd L env g x ∧ v < W := by
  cases t with
  | is i =>
    have : i = x := by simpa [exactIs] using h
    subst this
    exact ht
  | val i b =>
    simp only [exactIs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hb⟩ := h
    obtain ⟨hval, hle⟩ := ht
    have hv : v < μ := by omega
    have := (Modulus.lt (μ := μ))
    exact ⟨by rw [← hval, Nat.mod_eq_of_lt hv], by omega⟩
  | word o =>
    have hv : v = cd o := ht
    simp only [exactIs] at h
    split at h
    · rename_i o' hn
      have : o' = o := by simpa using h
      subst this
      exact ⟨by rw [den_word μ cd L env g (ctx_node hc hn), hv], by rw [hv]; exact Call.word_lt cd o'⟩
    · cases h
  | lit k =>
    have hv : v = k := ht
    simp only [exactIs] at h
    split at h
    · rename_i k' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hk⟩ := h
      exact ⟨by rw [den_num μ cd L env g (ctx_node hc hn), hv], by rw [hv]; exact hk⟩
    · rename_i k' hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hk⟩ := h
      have := (Modulus.lt (μ := μ))
      exact ⟨by rw [den_const μ cd L env g (ctx_node hc hn), hv, Nat.mod_eq_of_lt hk], by rw [hv]; omega⟩
    · cases h
  | exact k =>
    simp only [exactIs] at h
    split at h
    · rename_i k' hn
      have : k' = k := by simpa using h
      subst this
      exact ⟨by rw [den_wvar μ cd L env g (ctx_node hc hn)]; exact ht.1, ht.2⟩
    · cases h
  | pos k =>
    simp only [exactIs] at h
    split at h
    · rename_i k' hn
      have : k' = k := by simpa using h
      subst this
      exact ⟨by rw [den_wvar μ cd L env g (ctx_node hc hn)]; exact ht.1, ht.2.1⟩
    · cases h
  | pred k =>
    simp only [exactIs] at h
    split at h
    · rename_i a b hn
      split at h
      · rename_i j ha hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨rfl, hax, hbx⟩ := h
        obtain ⟨hv, hw⟩ := ht
        have lt : v < W := by omega
        refine ⟨?_, lt⟩
        rw [den_op μ cd L env g (ctx_node hc hn) (⟨hax, hbx, trivial⟩ : allBelow x [a,b])]
        simp only [List.map, Op.eval, den_wvar μ cd L env g (ctx_node hc ha),
          den_num μ cd L env g (ctx_node hc hb)]
        rw [show env j + W - 1 = v + W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt lt]
      · cases h
    · cases h
  | slot k mask scale base => simp [exactIs] at h
  | base k off lo hi => simp [exactIs] at h
  | way s ds => simp [exactIs] at h
  | addr j => simp [exactIs] at h
  | len a => simp [exactIs] at h
  | off x => simp [exactIs] at h
  | size a => simp [exactIs] at h
  | entry j x => simp [exactIs] at h
  | inside x a t => simp [exactIs] at h
  | guarded j x a t => simp [exactIs] at h
  | masked x a t y => simp [exactIs] at h
  | arr a => simp [exactIs] at h
  | any => simp [exactIs] at h
  | kept i => simp [exactIs] at h

theorem checkOuts_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {mt : List Seg} {mem : Nat → Nat} (hm : MemOk μ cd L env g mt mem) :
    ∀ (outs : List Nat) (off : Nat), checkOuts μ c mt off outs = true →
      readWords mem off outs.length = outs.map (den μ cd L env g)
  | [], _, _ => rfl
  | o :: os, off, h => by
      simp only [checkOuts] at h
      split at h
      · rename_i t hl
        simp only [Bool.and_eq_true] at h
        obtain ⟨hex, hrest⟩ := h
        have htag := mem_lookup mt mem off _ hm hl
        have hval := (exactIs_sound hc htag hex).1
        have ih := checkOuts_sound hc hm os (off + 32) hrest
        simp [readWords, ih, hval]
      · cases h

/-- A comparison's result is a word. -/
theorem bit_lt_W (p : Prop) [Decidable p] : (if p then 1 else 0) < W := by
  have h1 : 1 < W := by decide
  split <;> omega

theorem rel_cons {α β : Type} {R : α → β → Prop} {a : α} {t : List α} {st : List β}
    (h : Rel R (a :: t) st) : ∃ va sl, st = va :: sl ∧ R a va ∧ Rel R t sl := by
  cases st with
  | nil => simp [Rel] at h
  | cons va sl => exact ⟨va, sl, rfl, h.1, h.2⟩

theorem rel_cons2 {α β : Type} {R : α → β → Prop} {a b : α} {t : List α} {st : List β}
    (h : Rel R (a :: b :: t) st) : ∃ va vb sl, st = va :: vb :: sl ∧ R a va ∧ R b vb ∧ Rel R t sl := by
  obtain ⟨va, sl, rfl, ha, h'⟩ := rel_cons h
  obtain ⟨vb, sl', rfl, hb, h''⟩ := rel_cons h'
  exact ⟨va, vb, sl', rfl, ha, hb, h''⟩

theorem rel_cons3 {α β : Type} {R : α → β → Prop} {a b c : α} {t : List α} {st : List β}
    (h : Rel R (a :: b :: c :: t) st) :
    ∃ va vb vc sl, st = va :: vb :: vc :: sl ∧ R a va ∧ R b vb ∧ R c vc ∧ Rel R t sl := by
  obtain ⟨va, vb, sl, rfl, ha, hb, h'⟩ := rel_cons2 h
  obtain ⟨vc, sl', rfl, hc, h''⟩ := rel_cons h'
  exact ⟨va, vb, vc, sl', rfl, ha, hb, hc, h''⟩

/-- A literal on the tag stack is that word on the machine's. -/
theorem rel_lit {cd : Call} {L : Loops} {env : Env} {g : List Node} {k : Nat} {t : List Tag} {st : List Nat}
    (h : Rel (TagOk μ cd L env g) (.lit k :: t) st) : ∃ sl, st = k :: sl ∧ Rel (TagOk μ cd L env g) t sl := by
  obtain ⟨v, sl, rfl, hv, ht⟩ := rel_cons h
  have : v = k := hv
  subst this
  exact ⟨sl, rfl, ht⟩

/-- Subtracting one from a nonzero word by adding 2^256 - 1. -/
theorem pred_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {k v a : Nat}
    (hv : v = env k) (hlt : v < W) (hgt : 0 < v) (ha : a = W - 1) :
    TagOk μ cd L env g (.pred k) ((v + a) % W) := by
  subst ha
  have e : v + (W - 1) = (v - 1) + W := by omega
  have hmod : (v + (W - 1)) % W = v - 1 := by
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  show (v + (W - 1)) % W + 1 = env k ∧ env k < W
  rw [hmod, ← hv]
  exact ⟨by omega, hlt⟩

/-- One word of code copied, with its literal. -/
theorem memOk_copy {cd : Call} {L : Loops} {env : Env} {g : List Node} {mt : List Seg}
    {mem : Nat → Nat} (code : List Nat) (off dest : Nat) (h : MemOk μ cd L env g mt mem) :
    MemOk μ cd L env g (Seg.word dest (.lit (loadWord (fun k => (drop off code).getD k 0) 0)) :: mt)
      (copyCode code off dest 32 mem) := by
  intro asm ha
  refine holds_here (w := Seg.word dest _) (a := dest) rfl rfl (fun k h1 h2 => ?_) (fun k hk => ?_)
    (fun _ _ => loadWord_lt _ _) (h asm ha)
  · have h2' : k < dest + 32 := h2
    rw [Nat.zero_add, getD_loadWord _ 0 (by omega : k - dest < 32)]
    simp only [copyCode]
    rw [if_pos ⟨h1, h2'⟩, getD_drop, Nat.mod_mod, Nat.zero_add]
  · have hk' : k < dest ∨ dest + 32 ≤ k := hk
    simp only [copyCode]
    rw [if_neg (by omega)]

theorem copy_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} (code : List Nat) :
    ∀ (n off dest : Nat) (mt : List Seg) (mem : Nat → Nat),
      MemOk μ cd L env g mt mem →
      MemOk μ cd L env g (copyTags (drop off code) dest n mt) (copyCode code off dest (32 * n) mem)
  | 0, off, dest, mt, mem, h => by
      have e : copyCode code off dest (32 * 0) mem = mem := by
        funext k
        simp only [copyCode]
        rw [if_neg (by omega)]
      rw [e]
      exact h
  | n + 1, off, dest, mt, mem, h => by
      rw [show 32 * (n + 1) = 32 + 32 * n by omega, copyCode_split]
      simp only [copyTags]
      rw [drop_drop]
      exact copy_ok code n (off + 32) (dest + 32) _ _ (memOk_copy code off dest h)

/-! ### The instruction table -/

theorem decode_len {op : Nat} {rest : List Nat} {i : Instr} {len : Nat} (h : decode (op :: rest) = some (i, len)) :
    len - 1 = (if 0x5f ≤ op ∧ op ≤ 0x7f then op - 0x5f else 0) := by
  unfold decode at h
  by_cases hp : 0x5f ≤ op ∧ op ≤ 0x7f
  · simp only [hp, and_self, if_true] at h ⊢
    split at h
    · cases h
      omega
    · cases h
  · simp only [hp, if_false] at h ⊢
    split at h
    · cases h
      rfl
    · cases h

theorem drop_succ {α : Type} (n : Nat) (a : α) (l : List α) : drop (n + 1) (a :: l) = drop n l := rfl

/-- An entry of a checked table is the instruction the model decodes there,
    and a JUMPDEST entry is a destination the model allows. -/
theorem table_get {t : Trie (Instr × Nat)} {stop : Nat} :
    ∀ (l : List Nat) (base skip : Nat), tableOk t stop l base skip = true →
      ∀ (pc : Nat) (i : Instr) (len : Nat), base ≤ pc → pc < stop → t.get pc = some (i, len) →
        decode (drop (pc - base) l) = some (i, len) ∧ (i = .jumpdest → elem pc (jumpdests l base skip) = true)
  | [], base, _, h, pc, _, _, hb, hp, _ => by
      simp only [tableOk, decide_eq_true_eq] at h
      omega
  | op :: rest, base, s + 1, h, pc, i, len, hb, hp, hg => by
      simp only [tableOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with hstop | ⟨hnone, hrest⟩
      · omega
      · have hne : pc ≠ base := by
          intro e
          subst e
          rw [hnone] at hg
          cases hg
        have e : pc - base = (pc - (base + 1)) + 1 := by omega
        have ih := table_get rest (base + 1) s hrest pc i len (by omega) hp hg
        rw [e, drop_succ]
        exact ⟨ih.1, fun hj => by simpa [jumpdests] using ih.2 hj⟩
  | op :: rest, base, 0, h, pc, i, len, hb, hp, hg => by
      simp only [tableOk, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with hstop | h
      · omega
      · split at h
        · rename_i i0 len0 hd
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨hhere, hjd⟩, hrest⟩ := h
          by_cases e : pc = base
          · subst e
            rw [hhere] at hg
            cases hg
            refine ⟨by simpa [drop] using hd, fun hj => ?_⟩
            have hop := hjd hj
            simp [jumpdests, hop, elem]
          · have e' : pc - base = (pc - (base + 1)) + 1 := by omega
            have ih := table_get rest (base + 1) (len0 - 1) hrest pc i len (by omega) hp hg
            rw [e', drop_succ]
            refine ⟨ih.1, fun hj => ?_⟩
            have hmem := ih.2 hj
            rw [decode_len hd] at hmem
            simp only [jumpdests]
            split
            · simp only [elem]
              split
              · rfl
              · exact hmem
            · exact hmem
        · cases h

/-! ### The table, a stretch at a time -/

theorem splitN_append {α : Type} : ∀ (n : Nat) (l b : List α) (h t : List α),
    splitN n l = some (h, t) → splitN n (l ++ b) = some (h, t ++ b)
  | 0, l, b, h, t, e => by
      simp only [splitN] at e
      cases e
      rfl
  | _ + 1, [], _, _, _, e => by simp [splitN] at e
  | n + 1, a :: l, b, h, t, e => by
      simp only [splitN, List.cons_append] at e ⊢
      cases hs : splitN n l with
      | none =>
        rw [hs] at e
        cases e
      | some p =>
        obtain ⟨h', t'⟩ := p
        rw [hs] at e
        cases e
        rw [splitN_append n l b _ _ hs]

/-- An instruction read from some bytes is read the same with more after them. -/
theorem decode_append (l b : List Nat) (x : Instr × Nat) (h : decode l = some x) : decode (l ++ b) = some x := by
  cases l with
  | nil => simp [decode] at h
  | cons op rest =>
    simp only [decode, List.cons_append] at h ⊢
    split at h
    · rename_i hp
      rw [if_pos hp]
      split at h
      · rename_i bytes t e
        rw [splitN_append _ rest b bytes t e]
        exact h
      · cases h
    · rename_i hp
      rw [if_neg hp]
      exact h

/-- A stretch of the code that is checked, then the rest of the code
    checked from where the stretch ends: the whole is checked. -/
theorem table_pieces {t : Trie (Instr × Nat)} {stop : Nat} :
    ∀ (a b : List Nat) (pc s : Nat), pieceOk t a pc s = true → tableOk t stop b (pc + a.length) 0 = true →
      tableOk t stop (a ++ b) pc s = true
  | [], b, pc, s, ha, hb => by
      simp only [pieceOk, decide_eq_true_eq] at ha
      subst ha
      simpa using hb
  | op :: rest, b, pc, s + 1, ha, hb => by
      simp only [pieceOk, Bool.and_eq_true, decide_eq_true_eq] at ha
      simp only [List.cons_append, tableOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨ha.1, table_pieces rest b (pc + 1) s ha.2 ?_⟩
      rw [show pc + 1 + rest.length = pc + (op :: rest).length by simp [Nat.add_comm, Nat.add_left_comm]]
      exact hb
  | op :: rest, b, pc, 0, ha, hb => by
      simp only [pieceOk] at ha
      simp only [List.cons_append, tableOk, Bool.or_eq_true, decide_eq_true_eq]
      split at ha
      · rename_i i len hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        have hd' := decode_append (op :: rest) b (i, len) hd
        simp only [List.cons_append] at hd'
        rw [hd']
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine Or.inr ⟨ha.1, table_pieces rest b (pc + 1) (len - 1) ha.2 ?_⟩
        rw [show pc + 1 + rest.length = pc + (op :: rest).length by simp [Nat.add_comm, Nat.add_left_comm]]
        exact hb
      · cases ha

theorem bytesRev_split : ∀ (n2 n1 c : Nat), bytesRev (n2 + n1) c = bytesRev n2 c ++ bytesRev n1 (c / 256 ^ n2)
  | 0, n1, c => by simp [bytesRev]
  | n2 + 1, n1, c => by
      rw [show n2 + 1 + n1 = (n2 + n1) + 1 by omega]
      simp only [bytesRev, List.cons_append]
      rw [bytesRev_split n2 n1 (c / 256), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- The bytes of a number are its high bytes, then its low ones. -/
theorem bytesOf_split (n1 n2 c : Nat) : bytesOf (n1 + n2) c = bytesOf n1 (c >>> (8 * n2)) ++ bytesOf n2 c := by
  unfold bytesOf
  rw [Nat.add_comm, bytesRev_split, List.reverse_append, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- THE TABLE, IN PIECES. The first `n1` bytes of a code of `n1 + n2`, a
    stretch between two instructions, are checked on their own; then the
    rest, from offset `pc + n1`. -/
theorem tableOk_split {t : Trie (Instr × Nat)} {stop : Nat} (n1 n2 : Nat) {c pc : Nat}
    (ha : pieceOk t (bytesOf n1 (c >>> (8 * n2))) pc 0 = true)
    (hb : tableOk t stop (bytesOf n2 c) (pc + n1) 0 = true) :
    tableOk t stop (bytesOf (n1 + n2) c) pc 0 = true := by
  rw [bytesOf_split]
  exact table_pieces _ _ pc 0 ha (by rw [bytesOf_length]; exact hb)


theorem instr_decode {g : List Node} {c : Ctx} (hc : CtxOk g c) {pc : Nat} {i : Instr} {len : Nat}
    (h : c.instr pc = some (i, len)) : decode (drop pc c.code) = some (i, len) := by
  unfold Ctx.instr at h
  split at h
  · rename_i hp
    have := (table_get c.code 0 0 hc.table pc i len (Nat.zero_le _) hp h).1
    simpa using this
  · cases h

theorem dest_sound {g : List Node} {c : Ctx} (hc : CtxOk g c) {d : Nat}
    (h : c.dest d = true) : isDest c.code d = true := by
  unfold Ctx.dest at h
  split at h
  · rename_i len hi
    unfold Ctx.instr at hi
    split at hi
    · rename_i hp
      exact (table_get c.code 0 0 hc.table d .jumpdest len (Nat.zero_le _) hp hi).2 rfl
    · cases hi
  · cases h

/-! ### One instruction -/

/-- The machine is where the checker thinks it is, and the tags describe it. -/
def StateOk (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (s : CState) (m : Machine) : Prop :=
  m.pc = s.pc ∧ Rel (TagOk μ cd L env g) s.tags m.stack ∧ MemOk μ cd L env g s.mem m.mem

/-- One accepted instruction: the machine takes the same step and the tags still describe it. -/
theorem cexec_next {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cexec μ c i nxt s w = .next s' w') :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  cases i with
  | push v =>
    simp only [cexec] at h
    cases h
    exact ⟨⟨nxt, v :: st, mem⟩, rfl, rfl, ⟨rfl, hs⟩, hm⟩
  | revert => simp [cexec] at h
  | cdsize => simp [cexec] at h
  | callvalue => simp [cexec] at h
  | keccak => simp [cexec] at h
  | mul => simp [cexec] at h
  | div => simp [cexec] at h
  | or => simp [cexec] at h
  | xor => simp [cexec] at h
  | not =>
    simp only [cexec] at h
    split at h
    · rename_i a t
      cases h
      obtain ⟨sl, rfl, ht⟩ := rel_lit hs
      exact ⟨⟨nxt, _ :: sl, mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | sdiv => simp [cexec] at h
  | smod => simp [cexec] at h
  | gt | sgt | clz | mcopy | extcodecopy => simp [cexec] at h
  | slt => simp [cexec] at h
  | sar => simp [cexec] at h
  | exp => simp [cexec] at h
  | byte => simp [cexec] at h
  | mstore8 => simp [cexec] at h
  | cdcopy => simp [cexec] at h
  | staticcall => simp [cexec] at h
  | shl =>
    simp only [cexec] at h
    split at h
    · rename_i sh a t
      cases h
      obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
      exact ⟨⟨nxt, _ :: sl', mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | dup j =>
    simp only [cexec] at h
    split at h
    · rename_i t ht
      cases h
      obtain ⟨st', hd, hr⟩ := rel_dupN hs ht
      exact ⟨⟨nxt, st', mem⟩, by simp [execI, hd], rfl, hr, hm⟩
    · cases h
  | swap j =>
    simp only [cexec] at h
    split at h
    · rename_i t ht
      cases h
      obtain ⟨st', hd, hr⟩ := rel_swapN hs ht
      exact ⟨⟨nxt, st', mem⟩, by simp [execI, hd], rfl, hr, hm⟩
    · cases h
  | pop =>
    simp only [cexec] at h
    split at h
    · cases h
      obtain ⟨va, sl, rfl, _, ht⟩ := rel_cons hs
      exact ⟨⟨nxt, sl, mem⟩, rfl, rfl, ht, hm⟩
    · cases h
  | cdload =>
    simp only [cexec] at h
    split at h
    · rename_i o t
      cases h
      obtain ⟨sl, rfl, ht⟩ := rel_lit hs
      exact ⟨⟨nxt, cd o :: sl, mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | add =>
    simp only [cexec] at h
    split at h
    · rename_i a b t
      cases h
      obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
      exact ⟨⟨nxt, (a + b) % W :: sl', mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · rename_i k a t
      split at h
      · rename_i ha
        cases h
        obtain ⟨va, sl, rfl, hpos, hs'⟩ := rel_cons hs
        obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
        obtain ⟨hv, hlt, hgt⟩ := hpos
        exact ⟨⟨nxt, (va + a) % W :: sl', mem⟩, rfl, rfl, ⟨pred_ok hv hlt hgt ha, ht⟩, hm⟩
      · cases h
    · rename_i a k t
      split at h
      · rename_i ha
        cases h
        obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
        obtain ⟨vb, sl', rfl, hpos, ht⟩ := rel_cons hs'
        obtain ⟨hv, hlt, hgt⟩ := hpos
        refine ⟨⟨nxt, (a + vb) % W :: sl', mem⟩, rfl, rfl, ⟨?_, ht⟩, hm⟩
        rw [Nat.add_comm]
        exact pred_ok hv hlt hgt ha
      · cases h
    · cases h
  | mod => simp [cexec] at h
  | addmod => simp [cexec] at h
  | mulmod => simp [cexec] at h
  | lt =>
    simp only [cexec] at h
    split at h
    · rename_i a b t
      cases h
      obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs'
      exact ⟨⟨nxt, (if a < b then 1 else 0) :: sl', mem⟩, rfl, rfl, ⟨rfl, ht⟩, hm⟩
    · cases h
  | sub => simp [cexec] at h
  | eq => simp [cexec] at h
  | iszero => simp [cexec] at h
  | and => simp [cexec] at h
  | shr => simp [cexec] at h
  | mload =>
    simp only [cexec] at h
    split at h
    · rename_i o t
      split at h
      · rename_i ho
        split at h
        · rename_i v hv
          cases h
          obtain ⟨sl, rfl, ht⟩ := rel_lit hs
          have hok := mem_lookup mt mem o v hm hv
          exact ⟨⟨nxt, loadWord mem o :: sl, mem⟩, by simp [execI], rfl, ⟨hok, ht⟩, hm⟩
        · cases h
      · cases h
    · cases h
  | mstore =>
    simp only [cexec] at h
    split at h
    · rename_i o v t
      split at h
      · rename_i ho
        cases h
        obtain ⟨sl, rfl, hs'⟩ := rel_lit hs
        obtain ⟨vv, sl', rfl, hv, ht⟩ := rel_cons hs'
        exact ⟨⟨nxt, sl', storeWord mem o vv⟩, by simp [execI], rfl, ht,
          memOk_cons (tagOk_lt hv ho) hv hm⟩
      · cases h
    · cases h
  | codecopy =>
    simp only [cexec] at h
    split at h
    · rename_i dest off len t
      split at h
      · rename_i hal
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, hs2⟩ := rel_lit hs1
        obtain ⟨sl2, rfl, ht⟩ := rel_lit hs2
        have hcp := copy_ok (μ := μ) c.code (len / 32) off dest mt mem hm
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hal.2)] at hcp
        exact ⟨⟨nxt, sl2, copyCode c.code off dest len mem⟩, by simp [execI], rfl, ht, hcp⟩
      · cases h
    · cases h
  | jump =>
    simp only [cexec] at h
    split at h
    · rename_i d t
      split at h
      · rename_i hd
        cases h
        obtain ⟨sl, rfl, ht⟩ := rel_lit hs
        exact ⟨⟨d, sl, mem⟩, by simp [execI, dest_sound hc hd], rfl, ht, hm⟩
      · cases h
    · cases h
  | jumpi =>
    simp only [cexec] at h
    split at h
    · rename_i d cond t
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨sl1, rfl, ht⟩ := rel_lit hs1
      split at h
      · rename_i hz
        cases h
        exact ⟨⟨nxt, sl1, mem⟩, by simp [execI, hz], rfl, ht, hm⟩
      · rename_i hz
        split at h
        · rename_i hd
          cases h
          exact ⟨⟨d, sl1, mem⟩, by simp [execI, hz, dest_sound hc hd], rfl, ht, hm⟩
        · cases h
    · cases h
  | jumpdest =>
    simp only [cexec] at h
    cases h
    exact ⟨⟨nxt, st, mem⟩, rfl, rfl, hs, hm⟩
  | ret =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h

/-- Only RETURN ends the check, and then the machine returns the output nodes' values. -/
theorem cexec_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s : CState} {w : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cexec μ c i nxt s w = .done) :
    execI cd c.code i nxt m = .done (.returns (c.outs.map (den μ cd L env g))) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  cases i with
  | ret =>
    simp only [cexec] at h
    split at h
    · rename_i o len t
      split at h
      · rename_i hcond
        obtain ⟨ho, hlen, hout⟩ := hcond
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, _⟩ := rel_lit hs1
        subst hlen
        have hw := checkOuts_sound hc hm c.outs o hout
        simp [execI, Nat.mul_mod_right, hw]
      · cases h
    · cases h
  | push v => simp [cexec] at h
  | jumpdest => simp [cexec] at h
  | revert => simp [cexec] at h
  | cdsize => simp [cexec] at h
  | callvalue => simp [cexec] at h
  | keccak => simp [cexec] at h
  | mul => simp [cexec] at h
  | div => simp [cexec] at h
  | or => simp [cexec] at h
  | xor => simp [cexec] at h
  | not => simp only [cexec] at h; split at h <;> cases h
  | sdiv => simp [cexec] at h
  | smod => simp [cexec] at h
  | gt | sgt | clz | mcopy | extcodecopy => simp [cexec] at h
  | slt => simp [cexec] at h
  | sar => simp [cexec] at h
  | exp => simp [cexec] at h
  | byte => simp [cexec] at h
  | mstore8 => simp [cexec] at h
  | cdcopy => simp [cexec] at h
  | staticcall => simp [cexec] at h
  | shl => simp only [cexec] at h; split at h <;> cases h
  | dup j => simp only [cexec] at h; split at h <;> cases h
  | swap j => simp only [cexec] at h; split at h <;> cases h
  | pop => simp only [cexec] at h; split at h <;> cases h
  | cdload => simp only [cexec] at h; split at h <;> cases h
  | add =>
    simp only [cexec] at h
    split at h
    · cases h
    · split at h <;> cases h
    · split at h <;> cases h
    · cases h
  | addmod => simp [cexec] at h
  | mulmod => simp [cexec] at h
  | lt => simp only [cexec] at h; split at h <;> cases h
  | sub => simp [cexec] at h
  | eq => simp [cexec] at h
  | iszero => simp [cexec] at h
  | and => simp [cexec] at h
  | shr => simp [cexec] at h
  | mod => simp [cexec] at h
  | mload =>
    simp only [cexec] at h
    split at h
    · split at h
      · split at h <;> cases h
      · cases h
    · cases h
  | mstore =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h
  | codecopy =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h
  | jump =>
    simp only [cexec] at h
    split at h
    · split at h <;> cases h
    · cases h
  | jumpi =>
    simp only [cexec] at h
    split at h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h

/-! ### Reading a table by a region parameter -/

theorem holdsTable_get {mem : List Seg} {base : Nat} {table : List Nat} :
    ∀ (n i : Nat), holdsTable μ mem base table n = true → i ≤ n → holdsEntry μ mem base table i = true
  | 0, i, h, hi => by
      have : i = 0 := by omega
      subst this
      exact h
  | n + 1, i, h, hi => by
      simp only [holdsTable, Bool.and_eq_true] at h
      by_cases he : i = n + 1
      · subst he
        exact h.1
      · exact holdsTable_get n i h.2 (by omega)

/-- The steps `cslot` accepts: the machine takes the same step and the tags
    still describe it. -/
theorem cslot_next {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cslot μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  simp only [cslot] at h
  split at h
  · rename_i _ mk k t
    split at h
    · rename_i hlt
      cases h
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨vk, sl', rfl, hk, ht⟩ := rel_cons hs1
      have hv : vk = env k := hk.1
      refine ⟨⟨nxt, Nat.land mk vk :: sl', mem⟩, rfl, rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
      · rw [hv, Nat.zero_add, Nat.one_mul]
        exact Nat.and_comm _ _
      · omega
    · cases h
  · rename_i _ sh k mk sc base t
    split at h
    · rename_i hcond
      cases h
      obtain ⟨hsh, hfit⟩ := hcond
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨va, sl', rfl, ha, ht⟩ := rel_cons hs1
      obtain ⟨hv, _⟩ := ha
      have hle : sc * Nat.land (env k) mk ≤ sc * mk := Nat.mul_le_mul_left sc Nat.and_le_right
      have hva : va * 2 ^ sh ≤ (base + sc * mk) * 2 ^ sh := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨nxt, (va * 2 ^ sh) % W :: sl', mem⟩, by simp [execI, hsh], rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
      · rw [Nat.mod_eq_of_lt (by omega), hv, Nat.add_mul, Nat.mul_right_comm]
      · rw [← Nat.mul_right_comm, ← Nat.add_mul]
        exact hfit
    · cases h
  · rename_i _ b k mk sc base t
    split at h
    · rename_i hfit
      cases h
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨va, sl', rfl, ha, ht⟩ := rel_cons hs1
      obtain ⟨hv, _⟩ := ha
      have hle : sc * Nat.land (env k) mk ≤ sc * mk := Nat.mul_le_mul_left sc Nat.and_le_right
      refine ⟨⟨nxt, (b + va) % W :: sl', mem⟩, rfl, rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
      · rw [Nat.mod_eq_of_lt (by omega), hv]
        omega
      · omega
    · cases h
  · rename_i k mk sc base t r w0
    split at h
    · rename_i table mask j hn
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hj, hmask, hsc, hbase, hholds⟩ := hcond
        subst hj hmask hsc
        obtain ⟨va, sl, rfl, ha, ht⟩ := rel_cons hs
        obtain ⟨hv, _⟩ := ha
        have hentry := holdsTable_get mask (Nat.land (env j) mask) hholds Nat.and_le_right
        simp only [holdsEntry, Bool.and_eq_true, decide_eq_true_eq] at hentry
        obtain ⟨hlook, hlt⟩ := hentry
        have hok := mem_lookup mt mem _ _ hm hlook
        have hval' : loadWord mem (base + 32 * (env j &&& mask)) = nth table (Nat.land (env j) mask) := hok
        refine ⟨⟨nxt, loadWord mem (base + 32 * (env j &&& mask)) :: sl, mem⟩, ?_, rfl, ⟨⟨?_, ?_⟩, ht⟩, hm⟩
        · rw [hv]
          simp [execI]
        · rw [den_pick μ cd L env g (ctx_node hc hn), hval']
        · rw [hval']
          omega
      · cases h
    · cases h
  · rename_i _ b k off lo hi t
    split at h
    · rename_i hfit
      cases h
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
      obtain ⟨va, sl', rfl, ha, ht⟩ := rel_cons hs1
      obtain ⟨hv, hlo, hhi, _⟩ := ha
      refine ⟨⟨nxt, (b + va) % W :: sl', mem⟩, rfl, rfl, ⟨⟨?_, hlo, hhi, hfit⟩, ht⟩, hm⟩
      rw [Nat.mod_eq_of_lt (by omega), hv]
      omega
    · cases h
  · rename_i _ k off lo hi b t
    split at h
    · rename_i hfit
      cases h
      obtain ⟨va, sl0, rfl, ha, hs1⟩ := rel_cons hs
      obtain ⟨sl', rfl, ht⟩ := rel_lit hs1
      obtain ⟨hv, hlo, hhi, _⟩ := ha
      refine ⟨⟨nxt, (va + b) % W :: sl', mem⟩, rfl, rfl, ⟨⟨?_, hlo, hhi, hfit⟩, ht⟩, hm⟩
      rw [Nat.mod_eq_of_lt (by omega), hv]
      omega
    · cases h
  · cases h

/-! ### Arithmetic on words -/

theorem W_eq : W = 2 ^ 256 := rfl

theorem signed_lt (negative : Bool) (m : Nat) : signed negative m < W := by
  unfold signed
  split <;> exact Nat.mod_lt _ (by decide)

theorem sdivW_lt (x y : Nat) : sdivW x y < W := by
  unfold sdivW
  split
  · decide
  · exact signed_lt _ _

theorem smodW_lt (x y : Nat) : smodW x y < W := by
  unfold smodW
  split
  · decide
  · exact signed_lt _ _

theorem sltW_lt (x y : Nat) : sltW x y < W := by
  unfold sltW
  split <;> exact bit_lt_W _

theorem sarW_lt (s : Nat) {x : Nat} (hx : x < W) : sarW s x < W := by
  have hW : 0 < W := by decide
  unfold sarW
  split
  · split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    · omega
  · split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    · exact hW

theorem allBelowB_sound {k : Nat} : ∀ (l : List Nat), allBelowB k l = true → allBelow k l
  | [], _ => trivial
  | x :: l, h => by
      simp only [allBelowB, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, allBelowB_sound l h.2⟩

theorem len1 {α : Type} : ∀ {l : List α}, l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => nomatch h
  | _ :: _ :: l, h => absurd (Nat.succ.inj h) (Nat.succ_ne_zero l.length)

theorem len2 {α : Type} : ∀ {l : List α}, l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => nomatch h
  | [_], h => nomatch h
  | _ :: _ :: _ :: l, h => absurd (Nat.succ.inj (Nat.succ.inj h)) (Nat.succ_ne_zero l.length)

theorem len3 {α : Type} : ∀ {l : List α}, l.length = 3 → ∃ a b c, l = [a, b, c]
  | [a, b, c], _ => ⟨a, b, c, rfl⟩
  | [], h => nomatch h
  | [_], h => nomatch h
  | [_, _], h => nomatch h
  | _ :: _ :: _ :: _ :: l, h =>
    absurd (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))) (Nat.succ_ne_zero l.length)

theorem swap2_length {α : Type} : ∀ (l : List α), (swap2 l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

theorem map_swap2 {α β : Type} (f : α → β) : ∀ (l : List α), (swap2 l).map f = swap2 (l.map f)
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- External code is selected by the low 160 bits and zero-padded by CODECOPY. -/
theorem extcodecopy_step (cd : Call) (code : List Nat) (pc next addr dst off len : Nat)
    (s : List Nat) (mem : Nat → Nat) :
    execI cd code .extcodecopy next ⟨pc,addr::dst::off::len::s,mem⟩ =
      .next ⟨next,s,copyCode (cd.chain.codeAt (addr % 2^160)) off dst len mem⟩ := rfl

/-- The machine's step for an `Op`: its words leave the stack and its word
    takes their place. -/
theorem execI_op (cd : Call) (code : List Nat) (o : Op) (nxt pc : Nat) (vals rest : List Nat)
    (mem : Nat → Nat) (h : vals.length = o.arity) :
    execI cd code (instrOf o) nxt ⟨pc, vals ++ rest, mem⟩ = .next ⟨nxt, o.eval vals :: rest, mem⟩ := by
  cases o
  all_goals first
    | (obtain ⟨a, b, rfl⟩ := len2 h; rfl)
    | (obtain ⟨a, rfl⟩ := len1 h; rfl)
    | (obtain ⟨a, b, n, rfl⟩ := len3 h; rfl)

/-- What an `Op` leaves from words is a word. -/
theorem _root_.Adder.Op.eval_lt (o : Op) {vals : List Nat} (h : vals.length = o.arity) (hv : ∀ v, v ∈ vals → v < W) :
    o.eval vals < W := by
  have hW : 0 < W := by decide
  cases o
  case clz =>
    obtain ⟨a, rfl⟩ := len1 h
    show clzW a < W
    have : 256 < W := by decide
    unfold clzW; dsimp only; split <;> omega
  case iszero => obtain ⟨a, rfl⟩ := len1 h; exact bit_lt_W _
  case not =>
    obtain ⟨a, rfl⟩ := len1 h
    show W - 1 - a < W
    omega
  case addmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    have hn : n < W := hv n (by simp)
    show (if n = 0 then 0 else (a + b) % n) < W
    split
    · exact hW
    · rename_i hz
      exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) hn
  case mulmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    have hn : n < W := hv n (by simp)
    show (if n = 0 then 0 else (a * b) % n) < W
    split
    · exact hW
    · rename_i hz
      exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)) hn
  all_goals
    obtain ⟨a, b, rfl⟩ := len2 h
    have ha : a < W := hv a (by simp)
    have hb : b < W := hv b (by simp)
  case add => exact Nat.mod_lt _ hW
  case mul => exact Nat.mod_lt _ hW
  case sub => exact Nat.mod_lt _ hW
  case exp => exact Nat.mod_lt _ hW
  case div =>
    show (if b = 0 then 0 else a / b) < W
    split
    · exact hW
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  case mod =>
    show (if b = 0 then 0 else a % b) < W
    split
    · exact hW
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  case sdiv => exact sdivW_lt _ _
  case smod => exact smodW_lt _ _
  case slt => exact sltW_lt _ _
  case lt => exact bit_lt_W _
  case eq => exact bit_lt_W _
  case and => exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  case or =>
    rw [W_eq] at ha hb ⊢
    exact Nat.or_lt_two_pow ha hb
  case xor =>
    rw [W_eq] at ha hb ⊢
    exact Nat.xor_lt_two_pow ha hb
  case shl =>
    show (if a < 256 then (b * 2 ^ a) % W else 0) < W
    split
    · exact Nat.mod_lt _ hW
    · exact hW
  case shr =>
    show (if a < 256 then b / 2 ^ a else 0) < W
    split
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hb
    · exact hW
  case sar => exact sarW_lt _ hb
  case byte =>
    show (if a < 32 then b / 256 ^ (31 - a) % 256 else 0) < W
    split
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · exact hW

/-- An `Op` that commutes gives the same word with its first two exchanged. -/
theorem _root_.Adder.Op.eval_comm (o : Op) (hc : o.comm = true) {vals : List Nat} (h : vals.length = o.arity) :
    o.eval (swap2 vals) = o.eval vals := by
  cases o <;> simp only [Op.comm] at hc <;> try cases hc
  case add => obtain ⟨a, b, rfl⟩ := len2 h; show (b + a) % W = (a + b) % W; rw [Nat.add_comm]
  case mul => obtain ⟨a, b, rfl⟩ := len2 h; show (b * a) % W = (a * b) % W; rw [Nat.mul_comm]
  case addmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    show (if n = 0 then 0 else (b + a) % n) = (if n = 0 then 0 else (a + b) % n)
    rw [Nat.add_comm]
  case mulmod =>
    obtain ⟨a, b, n, rfl⟩ := len3 h
    show (if n = 0 then 0 else (b * a) % n) = (if n = 0 then 0 else (a * b) % n)
    rw [Nat.mul_comm]
  case eq =>
    obtain ⟨a, b, rfl⟩ := len2 h
    show (if b = a then 1 else 0) = (if a = b then 1 else 0)
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab.symm]
    · rw [if_neg hab, if_neg (fun e => hab e.symm)]
  case and => obtain ⟨a, b, rfl⟩ := len2 h; exact Nat.and_comm _ _
  case or => obtain ⟨a, b, rfl⟩ := len2 h; exact Nat.or_comm _ _
  case xor => obtain ⟨a, b, rfl⟩ := len2 h; exact Nat.xor_comm _ _

/-- Tags that are exactly some nodes: the stack starts with those nodes'
    values, each a word, and the tags after them describe the rest. -/
theorem exactAll_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    :
    ∀ (tags : List Tag) (xs : List Nat) (st : List Nat),
      exactAll μ c tags xs = true → Rel (TagOk μ cd L env g) tags st →
      ∃ rest, st = xs.map (den μ cd L env g) ++ rest ∧ (∀ v, v ∈ xs.map (den μ cd L env g) → v < W) ∧
        Rel (TagOk μ cd L env g) (drop xs.length tags) rest
  | tags, [], st, _, hr => ⟨st, rfl, fun v hv => by simp at hv, hr⟩
  | [], _ :: _, _, h, _ => by simp [exactAll] at h
  | t :: ts, x :: xs, st, h, hr => by
      simp only [exactAll, Bool.and_eq_true] at h
      obtain ⟨v, sl, rfl, hv, hrest⟩ := rel_cons hr
      obtain ⟨ev, lv⟩ := exactIs_sound hc hv h.1
      obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc ts xs sl h.2 hrest
      refine ⟨rest, by simp [ev], ?_, hdrop⟩
      intro u hu
      simp only [List.map, List.mem_cons] at hu
      rcases hu with rfl | hu
      · rw [← ev]; exact lv
      · exact hlt u hu

/-- The step `cword` accepts: the machine takes the same step and the tags
    still describe it. One proof for every `Op`. -/
theorem cword_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cword μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold cword at h
  split at h
  · cases h
  · rename_i r w0
    simp only at h
    split at h
    · rename_i o args hn
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hlen, hbelow, ways⟩ := hcond
        have hden := den_op μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hbelow)
        rcases ways with ⟨rfl, hexact⟩ | ⟨rev, he⟩
        case inr =>
          obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc tags (swap2 args) st he hs
          rw [swap2_length, hlen] at hdrop
          rcases rev with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> obtain ⟨a,b,rfl⟩ := len2 hlen
          · exact ⟨_, rfl, rfl, ⟨⟨hden.symm, bit_lt_W _⟩, hdrop⟩, hm⟩
          · exact ⟨_, rfl, rfl, ⟨⟨hden.symm, sltW_lt _ _⟩, hdrop⟩, hm⟩
        -- The words the instruction takes, as the stack holds them.
        have key : ∃ vals rest, st = vals ++ rest ∧ vals.length = o.arity ∧ (∀ v, v ∈ vals → v < W) ∧
            o.eval vals = den μ cd L env g r ∧ Rel (TagOk μ cd L env g) (drop o.arity tags) rest := by
          rcases hexact with he | ⟨hcomm, he⟩
          · obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc tags args st he hs
            exact ⟨_, rest, rfl, by simp [hlen], hlt, hden.symm, by rw [← hlen]; exact hdrop⟩
          · obtain ⟨rest, rfl, hlt, hdrop⟩ := exactAll_sound hc tags (swap2 args) st he hs
            refine ⟨_, rest, rfl, by simp [swap2_length, hlen], hlt, ?_,
              by rw [← hlen, ← swap2_length args]; exact hdrop⟩
            rw [hden, map_swap2, Op.eval_comm o hcomm (by simp [hlen])]
        obtain ⟨vals, rest, rfl, hvl, hlt, heval, hrel⟩ := key
        exact ⟨⟨nxt, o.eval vals :: rest, mem⟩, execI_op cd c.code o nxt mpc vals rest mem hvl, rfl,
          ⟨⟨heval, Op.eval_lt o hvl hlt⟩, hrel⟩, hm⟩
      · cases h
    · cases h

/-- The step `ccall` accepts: the machine takes the same step and the tags
    still describe it. -/
theorem ccall_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : ccall μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  have hW : 0 < W := by decide
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold ccall at h
  split at h
  · rename_i r w0
    split at h
    · rename_i hn
      cases h
      exact ⟨⟨nxt, cd.size % W :: st, mem⟩, rfl, rfl,
        ⟨⟨(den_size μ cd L env g (ctx_node hc hn)).symm, Nat.mod_lt _ hW⟩, hs⟩, hm⟩
    · cases h
  · rename_i r w0
    split at h
    · rename_i hn
      cases h
      exact ⟨⟨nxt, cd.value % W :: st, mem⟩, rfl, rfl,
        ⟨⟨(den_value μ cd L env g (ctx_node hc hn)).symm, Nat.mod_lt _ hW⟩, hs⟩, hm⟩
    · cases h
  · rename_i r w0
    split at h
    · rename_i t ts x htags hn
      simp only at htags
      subst htags
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hx, hex⟩ := hcond
        obtain ⟨v, sl, rfl, hv, hrest⟩ := rel_cons hs
        obtain ⟨ev, _⟩ := exactIs_sound hc hv hex
        refine ⟨⟨nxt, cd v :: sl, mem⟩, rfl, rfl, ⟨⟨?_, Call.word_lt cd v⟩, hrest⟩, hm⟩
        rw [den_read μ cd L env g (ctx_node hc hn) hx, ev]
      · cases h
    · cases h
  · rename_i r w0
    split at h
    · rename_i o len ts args htags hn
      simp only at htags
      subst htags
      split at h
      · rename_i hcond
        cases h
        obtain ⟨ho, hlen, hbelow, hmem⟩ := hcond
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
        obtain ⟨sl1, rfl, hrest⟩ := rel_lit hs1
        have hread := checkOuts_sound hc hm args o hmem
        have hl : len % 32 = 0 := by rw [hlen]; exact Nat.mul_mod_right 32 _
        have hd : len / 32 = args.length := by rw [hlen]; exact Nat.mul_div_cancel_left _ (by decide)
        refine ⟨⟨nxt, cd.hashWords (args.map (den μ cd L env g)) :: sl1, mem⟩, ?_, rfl, ⟨⟨?_, ?_⟩, hrest⟩, hm⟩
        · simp only [execI]
          rw [hlen, bytesAt_words, hread, ← flatMap_wordBytes]
          rfl
        · exact (den_keccak μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hbelow)).symm
        · exact Nat.mod_lt _ hW
      · cases h
    · cases h
  · cases h

theorem isNum_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {r k : Nat}
    (h : isNum c r k = true) : den μ cd L env g r = k := by
  unfold isNum at h
  split at h
  · rename_i k' hn
    have : k' = k := by simpa using h
    subst this
    exact den_num μ cd L env g (ctx_node hc hn)
  · cases h

/-- A node `isTest` accepts is 0 or 1. -/
theorem isTest_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {r : Nat}
    (h : isTest c r = true) : den μ cd L env g r = 0 ∨ den μ cd L env g r = 1 := by
  unfold isTest at h
  split at h
  · rename_i o args hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, hk⟩ := h
    rw [den_op μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hb)]
    split at hk
    · simp only [List.map, Op.eval]
      split <;> simp
    · simp only [List.map, Op.eval, sltW]
      repeat' split
      all_goals simp
    · simp only [List.map, Op.eval]
      split <;> simp
    · simp only [List.map, Op.eval]
      split <;> simp
    · cases hk
  · cases h

/-- A node `isBit` accepts is 0 or 1. -/
theorem isBit_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {r : Nat}
    (h : isBit c r = true) : den μ cd L env g r = 0 ∨ den μ cd L env g r = 1 := by
  unfold isBit at h
  split at h
  · rename_i o args hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, hk⟩ := h
    rw [den_op μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hb)]
    split at hk
    · simp only [List.map, Op.eval]
      split <;> simp
    · simp only [List.map, Op.eval, sltW]
      repeat' split
      all_goals simp
    · simp only [List.map, Op.eval]
      split <;> simp
    · simp only [List.map, Op.eval]
      split <;> simp
    · rename_i x y
      simp only [List.map, Op.eval]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
      have hle : Nat.land (den μ cd L env g x) (den μ cd L env g y) ≤ 1 := by
        rcases hk with (hx | hy) | ⟨hx, _⟩
        · rw [isNum_sound hc hx]
          exact Nat.and_le_left
        · rw [isNum_sound hc hy]
          exact Nat.and_le_right
        · have hb : den μ cd L env g x ≤ 1 := by
            rcases isTest_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hx with h0 | h1 <;> omega
          exact Nat.le_trans Nat.and_le_left hb
      omega
    · rename_i x y
      simp only [List.map, Op.eval]
      simp only [Bool.and_eq_true] at hk
      rcases isTest_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hk.1 with hx | hx <;>
        rcases isTest_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hk.2 with hy | hy <;>
        rw [hx, hy] <;> decide
    · cases hk
  · cases h

/-- The step `cstore` accepts: the machine stores the word at 0 or at 32,
    and the two `ite` nodes are what memory holds there afterwards. -/
theorem cstore_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cstore μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold cstore at h
  split at h
  · rename_i o v ts m0 m1 w0 htags
    simp only at htags
    subst htags
    split at h
    · rename_i k b t0 t1 b0 x0 y0 b1 x1 y1 hno hl0 hl1 hn0 hn1
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hko, hbo, hk5, hbit, hbe0, hb0, hx0, hy0, het0, hev0, hbe1, hb1, hx1, hy1, hev1, het1⟩ := hcond
        obtain ⟨vo, sl0, rfl, ho, hs1⟩ := rel_cons hs
        obtain ⟨vv, sl, rfl, hv, hrest⟩ := rel_cons hs1
        have htu0 := mem_lookup _ _ 0 t0 hm hl0
        have htu1 := mem_lookup _ _ 32 t1 hm hl1
        obtain ⟨e0, hw0⟩ := exactIs_sound hc htu0 het0
        obtain ⟨e1, hw1⟩ := exactIs_sound hc htu1 het1
        obtain ⟨ev0, hwv⟩ := exactIs_sound hc hv hev0
        obtain ⟨ev1, _⟩ := exactIs_sound hc hv hev1
        have d0 := den_ite μ cd L env g (ctx_node hc hn0) (hbe0 ▸ hb0) hx0 hy0
        have d1 := den_ite μ cd L env g (ctx_node hc hn1) (hbe1 ▸ hb1) hx1 hy1
        rw [hbe0] at d0
        rw [hbe1] at d1
        have hoff : vo = Op.eval .shl [5, den μ cd L env g b] := by
          rw [ho.1, den_op μ cd L env g (ctx_node hc hno) ⟨hko, hbo, trivial⟩]
          simp only [List.map, isNum_sound hc hk5]
        rcases isBit_sound (cd := cd) (L := L) (env := env) hc hbit with hz | hone
        · have hvo : vo = 0 := by rw [hoff, hz]; simp [Op.eval]
          subst hvo
          refine ⟨⟨nxt, sl, storeWord mem 0 vv⟩, by simp [execI], rfl, hrest, ?_⟩
          intro asm ha
          have h1 : Holds μ cd L env g asm (Seg.word 32 (.is m1) :: mt) mem :=
            holds_same (t := .is m1) ⟨by rw [d1, hz]; simpa using e1, hw1⟩ (hm asm ha)
          exact holds_store (t := .is m0) hwv ⟨by rw [d0, hz]; simpa using ev0, hwv⟩ h1
        · have h32 : (1 * 2 ^ 5) % W = 32 := by decide
          have hvo : vo = 32 := by rw [hoff, hone]; simpa [Op.eval] using h32
          subst hvo
          refine ⟨⟨nxt, sl, storeWord mem 32 vv⟩, by simp [execI], rfl, hrest, ?_⟩
          intro asm ha
          have h1 : Holds μ cd L env g asm (Seg.word 32 (.is m1) :: mt) (storeWord mem 32 vv) :=
            holds_store (t := .is m1) hwv ⟨by rw [d1, hone]; simpa using ev1, hwv⟩ (hm asm ha)
          refine holds_same (t := .is m0) ?_ h1
          rw [loadWord_store_other mem vv rfl rfl (by decide)]
          exact ⟨by rw [d0, hone]; simpa using e0, hw0⟩
      · cases h
    · cases h
  · cases h

/-! ### Steps, segments, whole runs -/

/-! ### Remembering less -/

/-- Read with no bit's value given, a word found is a write at that offset. -/
theorem wordTag_mem : ∀ (ws : List Seg) (o : Nat) (t : Tag), wordTag none ws o = some t →
    ∃ w, w ∈ ws ∧ w.place = .lit o ∧ w.tag = t
  | [], _, _, h => by simp [wordTag] at h
  | w :: ws, o, t, h => by
      have next : wordTag none ws o = some t → ∃ w', w' ∈ w :: ws ∧ w'.place = .lit o ∧ w'.tag = t := fun h' => by
        obtain ⟨w', hw, hp, ht⟩ := wordTag_mem ws o t h'
        exact ⟨w', List.mem_cons_of_mem _ hw, hp, ht⟩
      cases hp : w.place with
      | lit off =>
        simp only [wordTag, hp, Place.reach] at h
        split at h
        · rename_i hc
          cases h
          exact ⟨w, List.mem_cons_self, by rw [hp, hc.1], rfl⟩
        · split at h
          · exact next h
          · cases h
      | past n off lo =>
        simp only [wordTag, hp, Place.reach] at h
        split at h
        · exact next h
        · cases h
      | when b v off =>
        simp only [wordTag, hp, Place.reach] at h
        split at h
        · exact next h
        · cases h
      | gone off =>
        simp only [wordTag, hp, Place.reach] at h
        split at h
        · exact next h
        · cases h
      | region j lo =>
        simp only [wordTag, hp, Place.reach] at h
        split at h
        · exact next h
        · cases h

/-- And a byte found lies in a write at a literal offset. -/
theorem byteTag_mem : ∀ (ws : List Seg) (k : Nat) (x : Tag × Nat), byteTag none ws k = some x →
    ∃ w, w ∈ ws ∧ ∃ off, w.place = .lit off ∧ off ≤ k ∧ k < off + w.len
  | [], _, _, h => by simp [byteTag] at h
  | w :: ws, k, x, h => by
      have next : byteTag none ws k = some x →
          ∃ w', w' ∈ w :: ws ∧ ∃ off, w'.place = .lit off ∧ off ≤ k ∧ k < off + w'.len := fun h' => by
        obtain ⟨w', hw, hrest⟩ := byteTag_mem ws k x h'
        exact ⟨w', List.mem_cons_of_mem _ hw, hrest⟩
      cases hp : w.place with
      | lit off =>
        simp only [byteTag, hp, Place.reach] at h
        split at h
        · rename_i hc
          exact ⟨w, List.mem_cons_self, off, hp, hc.1, hc.2⟩
        · exact next h
      | past n off lo =>
        simp only [byteTag, hp, Place.reach] at h
        split at h
        · exact next h
        · cases h
      | when b v off =>
        simp only [byteTag, hp, Place.reach] at h
        split at h
        · cases h
        · exact next h
      | gone off =>
        simp only [byteTag, hp, Place.reach] at h
        split at h
        · cases h
        · exact next h
      | region j lo =>
        simp only [byteTag, hp, Place.reach] at h
        split at h
        · exact next h
        · cases h

/-- Where a word is found, each of its bytes is found as that word's. -/
theorem wordTag_bytes (asm : Option Given) : ∀ (ws : List Seg) (o : Nat) (t : Tag),
    wordTag asm ws o = some t → ∀ j, j < 32 → byteTag asm ws (o + j) = some (t, j)
  | [], _, _, h, _, _ => by simp [wordTag] at h
  | w :: ws, o, t, h, j, hj => by
      simp only [wordTag] at h
      simp only [byteTag]
      split at h
      · rename_i off hr
        split at h
        · rename_i hc
          obtain ⟨rfl, hl, hs⟩ := hc
          cases h
          rw [if_pos ⟨by omega, by omega⟩, hs, Nat.zero_add, show off + j - off = j by omega]
        · split at h
          · rename_i hd
            rw [if_neg (by omega)]
            exact wordTag_bytes asm ws o t h j hj
          · cases h
      · rename_i off hr
        split at h
        · rename_i hd
          rw [if_neg (by omega)]
          exact wordTag_bytes asm ws o t h j hj
        · cases h
      · exact wordTag_bytes asm ws o t h j hj
      · rename_i off hr
        split at h
        · rename_i hd
          rw [if_pos (by omega)]
          exact wordTag_bytes asm ws o t h j hj
        · cases h

/-- Writes at literal offsets are found the same whatever a read is told. -/
theorem tags_at (asm : Option Given) : ∀ (ws : List Seg), (∀ w, w ∈ ws → ∃ off, w.place = .lit off) →
    (∀ o, wordTag asm ws o = wordTag none ws o) ∧ ∀ k, byteTag asm ws k = byteTag none ws k
  | [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | w :: ws, h => by
      obtain ⟨off, hp⟩ := h w List.mem_cons_self
      obtain ⟨ihw, ihb⟩ := tags_at asm ws (fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))
      constructor
      · intro o
        simp only [wordTag, hp, Place.reach, ihw]
      · intro k
        simp only [byteTag, hp, Place.reach, ihb]

theorem bytesSub_get {small big : List Seg} : ∀ (n off : Nat), bytesSub small big off n = true →
    ∀ j, j < n → ∀ x, byteTag none small (off + j) = some x → byteTag none big (off + j) = some x
  | 0, _, _, _, hj, _, _ => by omega
  | n + 1, off, h, j, hj, x, hx => by
      simp only [bytesSub, Bool.and_eq_true] at h
      cases j with
      | zero =>
        rw [Nat.add_zero] at hx ⊢
        rw [hx] at h
        simpa using h.1
      | succ j =>
        have := bytesSub_get n (off + 1) h.2 j (by omega) x (by rwa [show off + 1 + j = off + (j + 1) by omega])
        rwa [show off + 1 + j = off + (j + 1) by omega] at this

theorem allSub_mem {small big : List Seg} : ∀ (ws : List Seg), allSub small big ws = true →
    ∀ w, w ∈ ws → segSub small big w = true
  | [], _, _, hw => by simp at hw
  | w0 :: ws, h, w, hw => by
      simp only [allSub, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact h.1
      · exact allSub_mem ws h.2 w hw'

/-- Writes may be dropped: the bytes they were about are forgotten. -/
theorem memOk_sub {cd : Call} {L : Loops} {env : Env} {g : List Node} {small big : List Seg}
    {mem : Nat → Nat} (hs : memSub small big = true) (h : MemOk μ cd L env g big mem) :
    MemOk μ cd L env g small mem := by
  have hall := allSub_mem small hs
  have hat : ∀ w, w ∈ small → ∃ off, w.place = .lit off := fun w hw => by
    have := hall w hw
    unfold segSub at this
    split at this
    · rename_i off hp
      exact ⟨off, hp⟩
    · cases this
  intro asm _
  obtain ⟨ew, eb⟩ := tags_at asm small hat
  obtain ⟨bigW, bigB⟩ := h none trivial
  constructor
  · intro o t ht
    rw [ew] at ht
    obtain ⟨w, hw, hp, _⟩ := wordTag_mem small o t ht
    have := hall w hw
    simp only [segSub, hp, ht, Bool.and_eq_true, decide_eq_true_eq] at this
    exact bigW o t this.1
  · intro k t i ht
    rw [eb] at ht
    obtain ⟨w, hw, off, hp, h1, h2⟩ := byteTag_mem small k _ ht
    have hsub := hall w hw
    have hbytes : bytesSub small big off w.len = true → byteTag none big k = some (t, i) := fun hb => by
      have := bytesSub_get w.len off hb (k - off) (by omega) (t, i) (by rwa [show off + (k - off) = k by omega])
      rwa [show off + (k - off) = k by omega] at this
    have hfound : byteTag none big k = some (t, i) := by
      simp only [segSub, hp] at hsub
      split at hsub
      · rename_i t' hword
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hsub
        rcases hsub.2 with hlen | hb
        · have hsmall := wordTag_bytes none small off t' hword (k - off) (by omega)
          rw [show off + (k - off) = k by omega, ht] at hsmall
          have hbig := wordTag_bytes none big off t' hsub.1 (k - off) (by omega)
          rw [show off + (k - off) = k by omega] at hbig
          rw [hbig, ← hsmall]
        · exact hbytes hb
      · exact hbytes hsub
    exact bigB k t i hfound

/-! ### Bytes of memory -/

theorem mapOpt_sound {f : Nat → Option Nat} {d : Nat → Nat} : ∀ (xs ys : List Nat),
    (∀ x y, f x = some y → d x = y) → mapOpt f xs = some ys → xs.map d = ys
  | [], ys, _, h => by simpa [mapOpt] using h
  | x :: xs, ys, hf, h => by
      simp only [mapOpt] at h
      split at h
      · rename_i y ys' hx hxs
        cases h
        simp [hf x y hx, mapOpt_sound xs ys' hf hxs]
      · cases h

/-- Where the bit has the value given, the node has the value found. -/
theorem evalAt_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {b v : Nat}
    (hb : den μ cd L env g b = v) : ∀ (fuel p k : Nat), evalAt c b v fuel p = some k → den μ cd L env g p = k
  | 0, _, _, h => by simp [evalAt] at h
  | fuel + 1, p, k, h => by
      simp only [evalAt] at h
      split at h
      · rename_i hp
        cases h
        rw [hp]
        exact hb
      · split at h
        · rename_i k' hn
          cases h
          exact den_num μ cd L env g (ctx_node hc hn)
        · rename_i o args hn
          split at h
          · rename_i hcond
            split at h
            · rename_i vals hm
              cases h
              rw [den_op μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hcond.2),
                mapOpt_sound args vals (fun x y hx => evalAt_sound hc hb fuel x y hx) hm]
            · cases h
          · cases h
        · cases h

/-- What is known of one of a bit's two places, the bit's value given or not. -/
theorem reach_when {cd : Call} {L : Loops} {env : Env} {g : List Node} {asm : Option Given}
    (ha : AsmOk μ cd L env g asm) (b v off : Nat) :
    (den μ cd L env g b = v →
      (Place.when b v off).reach asm = .here off ∨ (Place.when b v off).reach asm = .maybe off) ∧
    (den μ cd L env g b ≠ v →
      (Place.when b v off).reach asm = .absent ∨ (Place.when b v off).reach asm = .maybe off) := by
  cases asm with
  | none => simp [Place.reach]
  | some p =>
    cases p with
    | base k' a' => simp [Place.reach]
    | bit b' v' =>
      have ha' : den μ cd L env g b' = v' := ha
      by_cases hb : b' = b
      · subst hb
        by_cases hv : v' = v
        · subst hv
          exact ⟨fun _ => Or.inl (by simp [Place.reach]), fun h => absurd ha' h⟩
        · exact ⟨fun h => absurd (ha'.symm.trans h) hv, fun _ => Or.inl (by simp [Place.reach, hv])⟩
      · exact ⟨fun _ => Or.inr (by simp [Place.reach, hb]), fun _ => Or.inr (by simp [Place.reach, hb])⟩

/-- A write made at the offset tagged `d`, remembered at the places
    `placesOf` gives: the bytes there are the word's, and the rest of memory
    is as it was. -/
theorem memOk_places {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {d : Tag}
    {a : Nat} (hd : TagOk μ cd L env g d a) {w w' : List Nat} {ps : List Place}
    (hp : placesOf c d w = some (ps, w')) {n : Nat} {t : Tag} {s v : Nat} (hv : TagOk μ cd L env g t v)
    {ws : List Seg} {mem mem' : Nat → Nat}
    (hin : ∀ k, a ≤ k → k < a + n → mem' k % 256 = (bytesOf 32 v).getD (s + (k - a)) 0)
    (hout : ∀ k, (k < a ∨ a + n ≤ k) → mem' k = mem k) (hw : n = 32 → s = 0 → v < W)
    (hm : MemOk μ cd L env g ws mem) : MemOk μ cd L env g (segsAt n t s ps ++ ws) mem' := by
  unfold placesOf at hp
  split at hp
  · rename_i w0 o
    cases hp
    have ha : a = o := hd
    subst ha
    intro asm hasm
    exact holds_here (w := ⟨.lit a, n, t, s⟩) rfl hv hin hout hw (hm asm hasm)
  · rename_i p b w1
    split at hp
    · rename_i c0 c1 h0 h1
      split at hp
      · rename_i hbit
        cases hp
        have ha : a = den μ cd L env g p := hd.1
        intro asm hasm
        simp only [segsAt, List.cons_append, List.nil_append]
        obtain ⟨hyes0, hno0⟩ := reach_when hasm b 0 c0
        obtain ⟨hyes1, hno1⟩ := reach_when hasm b 1 c1
        rcases isBit_sound (cd := cd) (L := L) (env := env) hc hbit with hz | hone
        · have e : a = c0 := ha.trans (evalAt_sound hc hz _ _ _ h0)
          subst e
          have hidle : Holds μ cd L env g asm (⟨.when b 1 c1, n, t, s⟩ :: ws) mem := by
            rcases hno1 (by omega) with r | r
            · exact holds_absent r (hm asm hasm)
            · exact holds_maybe r (fun _ _ => rfl) (hm asm hasm)
          rcases hyes0 hz with r | r
          · exact holds_here (w := ⟨.when b 0 a, n, t, s⟩) r hv hin hout hw hidle
          · exact holds_maybe (w := ⟨.when b 0 a, n, t, s⟩) r hout hidle
        · have e : a = c1 := ha.trans (evalAt_sound hc hone _ _ _ h1)
          subst e
          have hreal : Holds μ cd L env g asm (⟨.when b 1 a, n, t, s⟩ :: ws) mem' := by
            rcases hyes1 hone with r | r
            · exact holds_here (w := ⟨.when b 1 a, n, t, s⟩) r hv hin hout hw (hm asm hasm)
            · exact holds_maybe (w := ⟨.when b 1 a, n, t, s⟩) r hout (hm asm hasm)
          rcases hno0 (by omega) with r | r
          · exact holds_absent r hreal
          · exact holds_maybe r (fun _ _ => rfl) hreal
      · cases hp
    · cases hp
  · rename_i w0 k off lo hi
    cases hp
    obtain ⟨ha, hlo, hhi, hfit⟩ := hd
    intro asm hasm
    simp only [segsAt, List.cons_append, List.nil_append]
    -- Told nothing of the parameter, the write lies somewhere above its
    -- lower bound; told its value, at that offset.
    have habove : ∀ j, j < lo + off → mem' j = mem j := fun j hj => hout j (Or.inl (by omega))
    cases asm with
    | none => exact holds_above (w := ⟨.past k off lo, n, t, s⟩) rfl habove (hm none hasm)
    | some p =>
      cases p with
      | bit b v => exact holds_above (w := ⟨.past k off lo, n, t, s⟩) rfl habove (hm _ hasm)
      | base k' a' =>
        have hk' : env k' = a' := hasm
        by_cases hk : k' = k
        · subst hk
          have hr : (Place.past k' off lo).reach (some (.base k' a')) = .here (a' + off) := by simp [Place.reach]
          have e : a = a' + off := by rw [ha, hk']
          subst e
          exact holds_here (w := ⟨.past k' off lo, n, t, s⟩) hr hv hin hout hw (hm _ hasm)
        · have hr : (Place.past k off lo).reach (some (.base k' a')) = .above (lo + off) := by simp [Place.reach, hk]
          exact holds_above (w := ⟨.past k off lo, n, t, s⟩) hr habove (hm _ hasm)
  · cases hp

theorem dataTag_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {o t : Tag} {ov : Nat} {w w' : List Nat} (ho : TagOk μ cd L env g o ov)
    (h : dataTag μ c o w = some (t, w')) : TagOk μ cd L env g t (cd ov) := by
  unfold dataTag at h
  split at h
  · rename_i w0 off
    cases h
    have : ov = off := ho
    subst this
    rfl
  · rename_i r w1 _
    split at h
    · rename_i x hn
      split at h
      · rename_i hcond
        cases h
        obtain ⟨ev, _⟩ := exactIs_sound hc ho hcond.2
        exact ⟨by rw [den_read μ cd L env g (ctx_node hc hn) hcond.1, ev], Call.word_lt cd ov⟩
      · cases h
    · cases h
  · cases h

/-- Where a bit's value is given, an `ite` on the bit is its arm. -/
theorem armOf_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {asm : Option Given} (ha : AsmOk μ cd L env g asm) (x : Nat) :
    den μ cd L env g (armOf c asm x) = den μ cd L env g x := by
  unfold armOf
  split
  · rename_i b v b' y z hn
    have hb : den μ cd L env g b = v := ha
    split
    · rename_i hcond
      obtain ⟨rfl, hbx, hy, hz⟩ := hcond
      rw [den_ite μ cd L env g (ctx_node hc hn) hbx hy hz, hb]
      split <;> rfl
    · rfl
  · rfl

theorem spanTag_bytes (asm : Option Given) (o : Nat) {t : Tag} {i k : Nat} :
    ∀ (ws : List Seg) (stop : Nat), spanTag asm o ws stop = some (t, i, k) →
      ∀ j, j < k → o + j < stop ∧ byteTag asm ws (o + j) = some (t, i + j)
  | [], _, h, _, _ => by cases h
  | w :: ws, stop, h, j, hj => by
    simp only [spanTag] at h
    simp only [byteTag]
    cases hr : w.place.reach asm <;> rw [hr] at h <;> simp only at h ⊢
    case here a =>
      split at h
      · rename_i hit
        cases h
        rw [if_pos ⟨by omega, by omega⟩]
        exact ⟨by omega, by rw [show w.start + (o + j - a) = w.start + (o - a) + j by omega]⟩
      · obtain ⟨lt, eq⟩ := spanTag_bytes asm o ws _ h j hj
        rename_i miss
        have out := outside miss
        clear miss
        split at lt <;> exact ⟨by omega, by rw [if_neg (by omega)]; exact eq⟩
    case maybe a =>
      split at h
      · cases h
      · obtain ⟨lt, eq⟩ := spanTag_bytes asm o ws _ h j hj
        rename_i miss
        have out := outside miss
        clear miss
        split at lt <;> exact ⟨by omega, by rw [if_neg (by omega)]; exact eq⟩
    case absent => exact spanTag_bytes asm o ws _ h j hj
    case above a =>
      split at h
      · obtain ⟨lt, eq⟩ := spanTag_bytes asm o ws _ h j hj
        exact ⟨by omega, by rw [if_pos (by omega)]; exact eq⟩
      · cases h

theorem checkSpans_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {asm : Option Given} {ws : List Seg} {mem : Nat → Nat} (hh : Holds μ cd L env g asm ws mem) {x : Nat} :
    ∀ (fuel n o f : Nat), checkSpans μ c asm ws x fuel o f n = true →
      ∀ j, j < n → mem (o + j) % 256 = (bytesOf 32 (den μ cd L env g x)).getD (f + j) 0
  | _, 0, _, _, _, _, hj => by omega
  | 0, _ + 1, _, _, h, _, _ => by cases h
  | fuel + 1, n + 1, o, f, h, j, hj => by
    simp only [checkSpans] at h
    split at h
    · rename_i t i k hit
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hex⟩, rest⟩ := h
      rcases Nat.lt_or_ge j k with lt | ge
      · obtain ⟨v, hv, hb⟩ := hh.2 _ _ _ (spanTag_bytes asm o ws _ hit j lt).2
        rw [← (exactIs_sound hc hv hex).1]
        exact hb
      · have eq := checkSpans_sound hc hh fuel _ _ _ rest (j-k) (by omega)
        rwa [show o + k + (j-k) = o+j by omega, show i + k + (j-k) = i+j by omega] at eq
    · cases h

theorem checkBytes_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {asm : Option Given} {ws : List Seg} {mem : Nat → Nat} (hh : Holds μ cd L env g asm ws mem) {x : Nat} :
    ∀ (n o f : Nat), checkBytes μ c asm ws x o f n = true →
      ∀ j, j < n → mem (o + j) % 256 = (bytesOf 32 (den μ cd L env g x)).getD (f + j) 0 :=
  fun n => checkSpans_sound hc hh n n

theorem checkParts_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {asm : Option Given} (ha : AsmOk μ cd L env g asm) {ws : List Seg} {mem : Nat → Nat}
    (hh : Holds μ cd L env g asm ws mem) :
    ∀ (xs : List Nat) (cuts : List (Nat × Nat)) (o : Nat), checkParts μ c asm ws o xs cuts = true →
      bytesAt mem o (cutsLen cuts) = cutBytes (xs.map (den μ cd L env g)) cuts
  | [], [], _, _ => rfl
  | x :: xs, (f, n) :: cuts, o, h => by
      simp only [checkParts, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hfit, hb⟩, hrest⟩ := h
      have hfirst := bytesAt_cut mem (bytesOf 32 (den μ cd L env g x)) n o f (by rw [bytesOf_length]; exact hfit)
        (fun j hj => by
          have := checkBytes_sound hc hh n o f hb j hj
          rwa [armOf_sound hc ha] at this)
      simp only [cutsLen, List.map, cutBytes]
      rw [bytesAt_add, hfirst, checkParts_sound hc ha hh xs cuts (o + n) hrest, wordBytes_eq]
  | [], _ :: _, _, h => by simp [checkParts] at h
  | _ :: _, [], _, h => by simp [checkParts] at h

theorem hashOk_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {ws : List Seg} {mem : Nat → Nat} (hm : MemOk μ cd L env g ws mem) {o : Nat} {xs : List Nat}
    {cuts : List (Nat × Nat)} {bw : Nat} (h : hashOk μ c ws o xs cuts bw = true) :
    bytesAt mem o (cutsLen cuts) = cutBytes (xs.map (den μ cd L env g)) cuts := by
  cases bw with
  | zero => exact checkParts_sound hc (asm := none) trivial (hm none trivial) xs cuts o h
  | succ b =>
    simp only [hashOk, Bool.and_eq_true] at h
    obtain ⟨⟨hbit, h0⟩, h1⟩ := h
    rcases isBit_sound (cd := cd) (L := L) (env := env) hc hbit with hz | hone
    · exact checkParts_sound hc (asm := some (.bit b 0)) hz (hm _ hz) xs cuts o h0
    · exact checkParts_sound hc (asm := some (.bit b 1)) hone (hm _ hone) xs cuts o h1

/-! ### A word that is one of a few, by a node -/

theorem wayVals_length (f : Nat → Nat) : ∀ (n v : Nat), (wayVals f v n).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [wayVals, wayVals_length f n (v + 1)]

theorem nth_wayVals (f : Nat → Nat) : ∀ (n v d : Nat), d < n → nth (wayVals f v n) d = f (v + d)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | n + 1, v, d + 1, h => by
      show nth (wayVals f (v + 1) n) d = f (v + (d + 1))
      rw [nth_wayVals f n (v + 1) d (by omega)]
      congr 1
      omega

/-- A literal on top and a word that is one of a few, under an instruction
    of two words: the result is one of as many. -/
theorem way_map [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} (o : Op) (har : o.arity = 2)
    (hlt : ∀ a b, o.eval [a, b] < W) {b sel : Nat} {ts : List Tag} {dsn : List Nat} {st : List Nat} {mem : Nat → Nat}
    (code : List Nat) (nxt pc : Nat)
    (hs : Rel (TagOk μ cd L env g) (.lit b :: .way sel dsn :: ts) st) :
    ∃ sl v, execI cd code (instrOf o) nxt ⟨pc, st, mem⟩ = .next ⟨nxt, v :: sl, mem⟩ ∧
      Rel (TagOk μ cd L env g) (.way sel (dsn.map fun d => o.eval [b, d]) :: ts) (v :: sl) := by
  obtain ⟨vb, vw, sl, rfl, hb, hw, hrest⟩ := rel_cons2 hs
  have eb : vb = b := hb
  subst eb
  obtain ⟨hpos, hval, _⟩ := hw
  refine ⟨sl, o.eval [vb, vw], execI_op cd code o nxt pc [vb, vw] sl mem (by rw [har]; rfl), ⟨?_, ?_, hlt _ _⟩, hrest⟩
  · rw [List.length_map]
    exact hpos
  · rw [List.length_map, nth_map_at _ _ _ (by omega), ← hval]

/-- A jump by a node tells apart at least one value and at most 33, and
    where fewer the node is below that many. -/
theorem waysOf_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) (sel : Nat) :
    0 < waysOf c sel ∧ waysOf c sel ≤ 33 ∧ (waysOf c sel < 33 → den μ cd L env g sel < waysOf c sel) := by
  unfold waysOf
  split
  · rename_i a b hn
    split
    · rename_i hlt
      have hd : den μ cd L env g sel = Nat.land (den μ cd L env g a) (den μ cd L env g b) := by
        rw [den_op μ cd L env g (ctx_node hc hn) ⟨hlt.1, hlt.2, trivial⟩]; rfl
      split
      · rename_i m hb
        split
        · rename_i hm
          refine ⟨by omega, by omega, fun _ => ?_⟩
          rw [hd, den_num μ cd L env g (ctx_node hc hb)]
          exact Nat.lt_succ_of_le Nat.and_le_right
        · exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩
      · split
        · rename_i m ha
          split
          · rename_i hm
            refine ⟨by omega, by omega, fun _ => ?_⟩
            rw [hd, den_num μ cd L env g (ctx_node hc ha)]
            exact Nat.lt_succ_of_le Nat.and_le_left
          · exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩
        · exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩
    · exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩
  · exact ⟨by decide, by decide, fun h => absurd h (by decide)⟩

theorem rightShift_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {i x a : Nat} (h : rightShift c i = some (x,a)) :
    den μ cd L env g i = den μ cd L env g x >>> a := by
  unfold rightShift at h
  split at h
  · rename_i k y hn
    split at h
    · rename_i n hk
      split at h
      · rename_i hl
        cases h
        rw [den_op μ cd L env g (ctx_node hc hn) ⟨hl.1,hl.2.1,trivial⟩]
        change Op.shr.eval [den μ cd L env g k, _] = _
        rw [den_num μ cd L env g (ctx_node hc hk)]
        simp [Op.eval, hl.2.2, Nat.shiftRight_eq_div_pow]
      · cases h
    · cases h
  · cases h

theorem wayStride_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx}
    (hc : CtxOk g c) {sel r mask d : Nat} (h : wayStride c sel r mask = some d) :
    waysOf c sel < 33 ∧ mask < W ∧
    mask &&& den μ cd L env g r = den μ cd L env g sel <<< d := by
  unfold wayStride at h
  split at h
  · rename_i s k hn
    split at h
    · rename_i m x b y a hk hs hr
      split at h
      · rename_i hl
        cases h
        obtain ⟨h1,h2,h3,rfl,h4,rfl,h5⟩ := hl
        refine ⟨?_,h5,?_⟩
        · simp [waysOf, hn, h1, h2, hk, h3]
          omega
        rw [den_op μ cd L env g (ctx_node hc hn) ⟨h1,h2,trivial⟩]
        change _ = (den μ cd L env g s &&& den μ cd L env g k) <<< _
        rw [den_num μ cd L env g (ctx_node hc hk), rightShift_sound hc hs, rightShift_sound hc hr]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        by_cases hi : b-a ≤ i
        · simp [hi, show b + (i - (b-a)) = a+i by omega, Bool.and_comm]
        · simp [hi]
      · cases h
    · cases h
  · cases h

/-- The steps `cway` accepts: the machine takes the same step and the tags
    still describe it. -/
theorem cway_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cway μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold cway at h
  split at h
  · rename_i mask r ts sel w0 htags
    simp only at htags
    subst htags
    split at h
    · rename_i d hd
      cases h
      obtain ⟨b, v, sl, rfl, hb, hv, hrest⟩ := rel_cons2 hs
      have eb : b = mask := hb
      subst b
      obtain ⟨hlt, hm', he⟩ := wayStride_sound (μ := μ) (cd := cd) (L := L) (env := env) hc hd
      obtain ⟨hp, _, hbound⟩ := waysOf_sound (μ := μ) (cd := cd) (L := L) (env := env) hc sel
      have hsel := hbound hlt
      refine ⟨⟨nxt, Op.and.eval [mask, v] :: sl, mem⟩, execI_op cd c.code .and nxt mpc [mask, v] sl mem rfl, rfl,
        ⟨⟨by rw [wayVals_length]; exact hp, ?_, Nat.lt_of_le_of_lt Nat.and_le_left hm'⟩, hrest⟩, hm⟩
      rw [wayVals_length, Nat.min_eq_left (by omega), nth_wayVals _ _ _ _ hsel, Nat.zero_add, hv.1]
      exact he
    · cases h
  · rename_i t x ts sel w0 htags
    simp only at htags
    subst htags
    split at h
    · rename_i hex
      cases h
      obtain ⟨a, vx, sl, rfl, ha, hx, hrest⟩ := rel_cons2 hs
      have ea := (exactIs_sound hc ha hex).1
      have ex : vx = x := hx
      subst ex
      obtain ⟨hpos, hle, hbound⟩ := waysOf_sound (μ := μ) (cd := cd) (L := L) (env := env) hc sel
      rw [← ea] at hbound
      refine ⟨⟨nxt, Op.byte.eval [a, vx] :: sl, mem⟩, execI_op cd c.code .byte nxt mpc [a, vx] sl mem rfl, rfl,
        ⟨⟨by rw [wayVals_length]; exact hpos, ?_, ?_⟩, hrest⟩, hm⟩
      · rw [wayVals_length, nth_wayVals _ _ _ _ (by omega), Nat.zero_add, ← ea]
        by_cases hin : a < waysOf c sel
        · rw [Nat.min_eq_left (by omega)]
        · have h33 : waysOf c sel = 33 := by
            by_cases hlt : waysOf c sel < 33
            · exact absurd (hbound hlt) hin
            · omega
          have h32 : ¬ a < 32 := by omega
          rw [Nat.min_eq_right (by omega), h33]
          simp [Op.eval, h32]
      · simp only [Op.eval]
        split
        · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
        · decide
    · cases h
  · rename_i b sel ds ts htags
    simp only at htags
    subst htags
    cases h
    obtain ⟨sl, v, hex, hrel⟩ := way_map (μ := μ) (cd := cd) (L := L) (env := env) (g := g) .add rfl
      (fun a b => by simp only [Op.eval]; exact Nat.mod_lt _ (by decide)) c.code nxt mpc (mem := mem) hs
    exact ⟨⟨nxt, v :: sl, mem⟩, hex, rfl, hrel, hm⟩
  · rename_i b sel ds ts htags
    simp only at htags
    subst htags
    cases h
    obtain ⟨sl, v, hex, hrel⟩ := way_map (μ := μ) (cd := cd) (L := L) (env := env) (g := g) .sub rfl
      (fun a b => by simp only [Op.eval]; exact Nat.mod_lt _ (by decide)) c.code nxt mpc (mem := mem) hs
    exact ⟨⟨nxt, v :: sl, mem⟩, hex, rfl, hrel, hm⟩
  · cases h

/-- The steps `cbytes` accepts: the machine writes what the state then
    remembers, or hashes the bytes the `hash` node names. -/
theorem cbytes_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {i : Instr} {nxt : Nat} {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : Rel (TagOk μ cd L env g) s.tags m.stack) (hm : MemOk μ cd L env g s.mem m.mem)
    (h : cbytes μ c i nxt s w = some (s', w')) :
    ∃ m', execI cd c.code i nxt m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  simp only at hs hm
  unfold cbytes at h
  split at h
  · rename_i p v ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i ps w1 hp
      split at h
      · rename_i hb
        cases h
        obtain ⟨a, sl0, rfl, ha, hs1⟩ := rel_cons hs
        obtain ⟨vv, sl, rfl, hv, hrest⟩ := rel_cons hs1
        refine ⟨⟨nxt, sl, storeWord mem a vv⟩, by simp [execI], rfl, hrest, ?_⟩
        show MemOk μ cd L env g _ (storeWord mem a vv)
        exact memOk_places hc ha hp hv
          (fun k h1 h2 => by rw [storeWord_in mem a vv h1 h2, Nat.zero_add, getD_bytesOf_mod])
          (fun k hk => storeWord_out mem a vv hk) (fun _ _ => tagOk_lt hv hb) hm
      · cases h
    · cases h
  · rename_i k off lo hi v ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i ps w1 hp
      split at h
      · rename_i hb
        cases h
        obtain ⟨a, sl0, rfl, ha, hs1⟩ := rel_cons hs
        obtain ⟨vv, sl, rfl, hv, hrest⟩ := rel_cons hs1
        refine ⟨⟨nxt, sl, storeWord mem a vv⟩, by simp [execI], rfl, hrest, ?_⟩
        show MemOk μ cd L env g _ (storeWord mem a vv)
        exact memOk_places hc ha hp hv
          (fun k h1 h2 => by rw [storeWord_in mem a vv h1 h2, Nat.zero_add, getD_bytesOf_mod])
          (fun k hk => storeWord_out mem a vv hk) (fun _ _ => tagOk_lt hv hb) hm
      · cases h
    · cases h
  · rename_i d v ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i ps w1 hp
      cases h
      obtain ⟨a, sl0, rfl, ha, hs1⟩ := rel_cons hs
      obtain ⟨vv, sl, rfl, hv, hrest⟩ := rel_cons hs1
      refine ⟨⟨nxt, sl, storeByte mem a vv⟩, by simp [execI], rfl, hrest, ?_⟩
      show MemOk μ cd L env g _ (storeByte mem a vv)
      exact memOk_places hc ha hp hv
        (fun k h1 h2 => by
          have : k = a := by omega
          rw [this, Nat.sub_self, Nat.add_zero, getD_bytesOf_last]
          simp [storeByte])
        (fun k hk => by
          simp only [storeByte]
          rw [if_neg (by omega)])
        (fun h _ => by omega) hm
    · cases h
  · rename_i d o n ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i t w1 hdt
      split at h
      · rename_i ps w2 hp
        split at h
        · rename_i hn
          cases h
          obtain ⟨a, sl0, rfl, ha, hs1⟩ := rel_cons hs
          obtain ⟨ov, sl1, rfl, ho, hs2⟩ := rel_cons hs1
          obtain ⟨sl, rfl, hrest⟩ := rel_lit hs2
          refine ⟨⟨nxt, sl, copyData cd.data ov a n mem⟩, by simp [execI], rfl, hrest, ?_⟩
          show MemOk μ cd L env g _ (copyData cd.data ov a n mem)
          exact memOk_places hc ha hp (dataTag_sound hc ho hdt)
            (fun k h1 h2 => by
              simp only [copyData]
              rw [if_pos ⟨h1, h2⟩, Nat.zero_add, Nat.mod_mod]
              exact (getD_loadWord cd.data ov (by omega)).symm)
            (fun k hk => by
              simp only [copyData]
              rw [if_neg (by omega)])
            (fun _ _ => Call.word_lt cd ov) hm
        · cases h
      · cases h
    · cases h
  · rename_i o len ts htags
    simp only at htags
    subst htags
    split at h
    · rename_i r bw w1
      split at h
      · rename_i args cuts hn
        split at h
        · rename_i hcond
          cases h
          obtain ⟨hlen, hbelow, hok⟩ := hcond
          obtain ⟨sl, rfl, hs1⟩ := rel_lit hs
          obtain ⟨sl1, rfl, hrest⟩ := rel_lit hs1
          have hbytes := hashOk_sound hc hm hok
          refine ⟨⟨nxt, cd.hashParts (args.map (den μ cd L env g)) cuts :: sl1, mem⟩, ?_, rfl, ⟨⟨?_, ?_⟩, hrest⟩, hm⟩
          · simp only [execI]
            rw [hlen, hbytes]
            rfl
          · exact (den_hash μ cd L env g (ctx_node hc hn) (allBelowB_sound _ hbelow)).symm
          · exact Nat.mod_lt _ (by decide)
        · cases h
      · cases h
    · cases h
  · exact cway_next hc hs hm h

theorem rawStep_next [Modulus μ]
 {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : rawStep μ c s w = .next s' w') :
    ∃ m', step cd c.code m = .next m' ∧ StateOk μ cd L env g s' m' := by
  unfold rawStep at h
  split at h
  · rename_i i len hi
    obtain ⟨hpc, hst, hmem⟩ := hs
    have hgoal : ∃ m', execI cd c.code i (s.pc + len) m = .next m' ∧ StateOk μ cd L env g s' m' := by
      split at h
      · rename_i s1 w1 hslot
        cases h
        exact cslot_next hc hst hmem hslot
      · split at h
        · rename_i s1 w1 hword
          cases h
          exact cword_next hc hst hmem hword
        · split at h
          · rename_i s1 w1 hcall
            cases h
            exact ccall_next hc hst hmem hcall
          · split at h
            · rename_i s1 w1 hstore
              cases h
              exact cstore_next hc hst hmem hstore
            · split at h
              · rename_i s1 w1 hbytes
                cases h
                exact cbytes_next hc hst hmem hbytes
              · exact cexec_next hc hst hmem h
    obtain ⟨m', hm', hok⟩ := hgoal
    refine ⟨m', ?_, hok⟩
    unfold step
    rw [hpc, instr_decode hc hi]
    exact hm'
  · cases h

theorem rawStep_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s : CState} {w : List Nat} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : rawStep μ c s w = .done) :
    step cd c.code m = .done (.returns (c.outs.map (den μ cd L env g))) := by
  unfold rawStep at h
  split at h
  · rename_i i len hi
    obtain ⟨hpc, hst, hmem⟩ := hs
    unfold step
    rw [hpc, instr_decode hc hi]
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · exact cexec_done hc hst hmem h
  · cases h

theorem shadowed_lit {a b : Nat} {w : Seg} (h : shadowed a b w = true) :
    ∃ d, w.place = .lit d ∧ a ≤ d ∧ d + w.len ≤ b := by
  unfold shadowed at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, by assumption, h⟩
  · cases h

theorem filter_tags (asm : Option Given) (a b : Nat) (ws : List Seg) :
    (∀ o, o + 32 ≤ a ∨ b ≤ o →
      wordTag asm (ws.filter fun v => !shadowed a b v) o = wordTag asm ws o) ∧
    (∀ k, k < a ∨ b ≤ k →
      byteTag asm (ws.filter fun v => !shadowed a b v) k = byteTag asm ws k) := by
  induction ws with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | cons w ws ih =>
    cases hs : shadowed a b w
    · constructor
      · intro o ho
        simp only [List.filter_cons, hs, Bool.not_false, ↓reduceIte, wordTag, ih.1 o ho]
      · intro k hk
        simp only [List.filter_cons, hs, Bool.not_false, ↓reduceIte, byteTag, ih.2 k hk]
    · obtain ⟨d, hp, ha, hb⟩ := shadowed_lit hs
      constructor
      · intro o ho
        simp only [List.filter_cons, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, wordTag, hp, Place.reach,
          ih.1 o ho]
        rw [if_neg (by omega), if_pos (by omega)]
      · intro k hk
        simp only [List.filter_cons, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, byteTag, hp, Place.reach,
          ih.2 k hk]
        rw [if_neg (by omega)]

theorem compact_tags (asm : Option Given) : ∀ (n : Nat) (ws : List Seg),
    (∀ o, wordTag asm (compact n ws) o = wordTag asm ws o) ∧
    (∀ k, byteTag asm (compact n ws) k = byteTag asm ws k)
  | 0, _ | _ + 1, [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1, w :: ws => by
    obtain ⟨hw,hb⟩ := compact_tags asm n ws
    cases hp : w.place
    case lit a =>
      obtain ⟨fw,fb⟩ := filter_tags asm a (a + w.len) (compact n ws)
      constructor
      · intro o
        simp only [compact, hp, wordTag, Place.reach]
        split
        · rfl
        split
        · rename_i h
          exact (fw o h).trans (hw o)
        · rfl
      · intro k
        simp only [compact, hp, byteTag, Place.reach]
        split
        · rfl
        · exact (fb k (outside (by assumption))).trans (hb k)
    all_goals constructor <;> intro k <;> simp only [compact, hp, wordTag, byteTag, hw, hb]

theorem cstep_raw {c : Ctx} {s s' : CState} {w w' : List Nat} (h : cstep μ c s w = .next s' w') :
    ∃ t n, rawStep μ c s w = .next t w' ∧ s' = { t with mem := compact n t.mem } := by
  unfold cstep at h
  cases hr : rawStep μ c s w <;> rw [hr] at h
  case next t u =>
    simp only at h
    split at h
    · cases h
      exact ⟨_, 0, rfl, rfl⟩
    · cases h
      exact ⟨t, _, rfl, rfl⟩
  all_goals cases h

theorem cstep_next [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s s' : CState} {w w' : List Nat} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : cstep μ c s w = .next s' w') :
    ∃ m', step cd c.code m = .next m' ∧ StateOk μ cd L env g s' m' := by
  obtain ⟨t,n,hr,rfl⟩ := cstep_raw h
  obtain ⟨m',hm,hpc,hst,hmem⟩ := rawStep_next hc hs hr
  refine ⟨m',hm,hpc,hst,fun asm ha => ?_⟩
  simp only [Holds, (compact_tags asm n t.mem).1, (compact_tags asm n t.mem).2]
  exact hmem asm ha

theorem cstep_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s : CState} {w : List Nat} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : cstep μ c s w = .done) :
    step cd c.code m = .done (.returns (c.outs.map (den μ cd L env g))) := by
  apply rawStep_done hc hs
  unfold cstep at h
  cases hr : rawStep μ c s w <;> rw [hr] at h
  case next => simp only at h; split at h <;> cases h
  all_goals first | rfl | cases h

theorem reaches_next {cd : Call} {code : List Nat} {m m' : Machine} {out : Outcome}
    (h : step cd code m = .next m') : Reaches cd code m' out → Reaches cd code m out
  | ⟨fuel, hf⟩ => ⟨fuel + 1, by simp [exec, h, hf]⟩

theorem reaches_done {cd : Call} {code : List Nat} {m : Machine} {out : Outcome}
    (h : step cd code m = .done out) : Reaches cd code m out :=
  ⟨1, by simp [exec, h]⟩

/-- A run that has ended ends the same way with more fuel. -/
theorem exec_more (cd : Call) (code : List Nat) : ∀ (fuel k : Nat) (m : Machine) (out : Outcome),
    exec cd code fuel m = some out → exec cd code (fuel + k) m = some out
  | 0, _, _, _, h => by simp [exec] at h
  | fuel + 1, k, m, out, h => by
      rw [show fuel + 1 + k = fuel + k + 1 by omega]
      simp only [exec] at h ⊢
      cases hs : step cd code m with
      | next m' => rw [hs] at h; simpa [hs] using exec_more cd code fuel k m' out h
      | invoke input target resume =>
        rw [hs] at h
        cases hr : exec input target fuel ⟨0, [], fun _ => 0⟩ with
        | none => simp [hr] at h
        | some result =>
          simp only [hr] at h
          simp only [exec_more input target fuel k _ _ hr]
          exact exec_more cd code fuel k _ _ h
      | done o => rw [hs] at h; simpa [hs] using h
      | fail => rw [hs] at h; simp at h

/-- The two independent fuel witnesses need not agree. Increase each
    to their sum before stepping over the call. -/
theorem reaches_invoke {cd input : Call} {code target : List Nat} {m : Machine}
    {resume : Outcome → Machine} {result out : Outcome}
    (h : step cd code m = .invoke input target resume)
    (sub : Runs input target result) (tail : Reaches cd code (resume result) out) :
    Reaches cd code m out := by
  obtain ⟨a, ha⟩ := sub
  obtain ⟨b, hb⟩ := tail
  refine ⟨a + b + 1, ?_⟩
  simp only [exec, h, exec_more input target a b _ _ ha]
  rw [Nat.add_comm]
  exact exec_more cd code b a _ _ hb

def satelliteInput (cd : Call) (mem : Nat → Nat) (off len : Nat) : Call :=
  ⟨fun i => if i < len then mem (off+i) % 256 else 0, len, 0, cd.chain⟩

/-- The endpoint proof is consumed once. No assumption about hash
    injectivity or the behavior of unregistered code is needed. -/
theorem satellite_sound {cd : Call} {code : List Nat} {a b : Satellite}
    {pc d src dst : Nat} {mem : Nat → Nat} {s ws : List Nat} {out : Outcome}
    (ok : satelliteOk a b = true) (pin : cd.chain.codeAt b.addr = a.code)
    (op : decode (drop pc code) = some (.staticcall,d))
    (id : (satelliteInput cd mem src (32*(b.inputs+1))) 0 = b.id)
    (sub : ∀ input : Call, input 0 = a.id → input = satelliteInput cd mem src (32*(a.inputs+1)) →
      Runs input a.code (.returns ws))
    (width : ws.length = a.outputs)
    (tail : Reaches cd code ⟨pc+d,1::s,copyBytes (wordsBytes ws) dst (32*b.outputs) mem⟩ out) :
    Reaches cd code ⟨pc,(W-1)::b.addr::src::(32*(b.inputs+1))::dst::(32*b.outputs)::s,mem⟩ out := by
  simp only [satelliteOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨rfl, ne⟩, hp⟩, _⟩ := ok
  have run := sub _ id rfl
  apply reaches_invoke (resume := fun
    | .returns xs => ⟨pc+d,1::s,copyBytes (wordsBytes xs) dst (32*ws.length) mem⟩
    | .raw bs => ⟨pc+d,1::s,copyBytes bs dst (32*ws.length) mem⟩
    | .reverts bs => ⟨pc+d,0::s,copyBytes bs dst (32*ws.length) mem⟩) _ run
  · simp only [width]; exact tail
  · simp only [width,step,op,execI,ne_eq,not_true_eq_false,if_false,hp,pin,ne, Bool.false_eq_true,satelliteInput]
    congr 1

/-- A call ends one way: the model is a function of the code and the
    calldata. So two theorems about the same bytes are about the same
    outcome. -/
theorem _root_.Adder.Runs.unique {cd : Call} {code : List Nat} {a b : Outcome} (ha : Runs cd code a) (hb : Runs cd code b) :
    a = b := by
  obtain ⟨fa, ha⟩ := ha
  obtain ⟨fb, hb⟩ := hb
  have h1 := exec_more cd code fa fb _ _ ha
  have h2 := exec_more cd code fb fa _ _ hb
  rw [Nat.add_comm] at h2
  exact Option.some.inj (h1.symm.trans h2)

/-- Checked steps that stop at a state: the machine gets to a state it describes. -/
theorem crun_at [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {b : CState} {out : Outcome}
    (k : ∀ m', StateOk μ cd L env g b m' → Reaches cd c.code m' out) :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .at b → Reaches cd c.code m out
  | 0, s, _, m, hs, h => by
      simp only [crun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hs hstep
        exact reaches_next hm' (crun_at hc k n s' w' m' hs' h)
      · cases h
      · cases h

/-- Checked steps that end in RETURN: the machine returns the kernel's outputs. -/
theorem crun_done [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .done →
        Reaches cd c.code m (.returns (c.outs.map (den μ cd L env g)))
  | 0, _, _, _, _, h => by simp [crun] at h
  | n + 1, s, w, m, hs, h => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hs hstep
        exact reaches_next hm' (crun_done hc n s' w' m' hs' h)
      · rename_i hstep
        exact reaches_done (cstep_done hc hs hstep)
      · cases h

/-! ### A branch on a region parameter -/

theorem rel_map {cd : Call} {L : Loops} {env : Env} {g : List Node} {f : Tag → Tag}
    (hf : ∀ t v, TagOk μ cd L env g t v → TagOk μ cd L env g (f t) v) :
    ∀ (ts : List Tag) (st : List Nat), Rel (TagOk μ cd L env g) ts st → Rel (TagOk μ cd L env g) (ts.map f) st
  | [], [], _ => by simp [Rel]
  | [], _ :: _, h => by simp [Rel] at h
  | _ :: _, [], h => by simp [Rel] at h
  | t :: ts, v :: st, h => ⟨hf t v h.1, rel_map hf ts st h.2⟩

theorem toPos_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {k : Nat} (hk : env k ≠ 0) :
    ∀ (t : Tag) (v : Nat), TagOk μ cd L env g t v → TagOk μ cd L env g (toPos k t) v
  | .exact j, v, h => by
      simp only [toPos]
      split
      · rename_i hj
        subst hj
        have h1 : v = env j := h.1
        exact ⟨h.1, h.2, by omega⟩
      · exact h
  | .lit _, _, h => h
  | .val _ _, _, h => h
  | .is _, _, h => h
  | .word _, _, h => h
  | .pos _, _, h => h
  | .pred _, _, h => h
  | .slot _ _ _ _, _, h => h
  | .base _ _ _ _, _, h => h
  | .way _ _, _, h => h
  | .addr _, _, h => h
  | .len _, _, h => h
  | .off _, _, h => h
  | .size _, _, h => h
  | .entry _ _, _, h => h
  | .inside _ _ _, _, h => h
  | .guarded _ _ _ _, _, h => h
  | .masked _ _ _ _, _, h => h
  | .arr _, _, h => h
  | .any, _, h => h
  | .kept _, _, h => h

theorem toZero_ok {cd : Call} {L : Loops} {env : Env} {g : List Node} {k : Nat} (hk : env k = 0) :
    ∀ (t : Tag) (v : Nat), TagOk μ cd L env g t v → TagOk μ cd L env g (toZero k t) v
  | .exact j, v, h => by
      simp only [toZero]
      split
      · rename_i hj
        subst hj
        have h1 : v = env j := h.1
        show v = 0
        omega
      · exact h
  | .lit _, _, h => h
  | .val _ _, _, h => h
  | .is _, _, h => h
  | .word _, _, h => h
  | .pos _, _, h => h
  | .pred _, _, h => h
  | .slot _ _ _ _, _, h => h
  | .base _ _ _ _, _, h => h
  | .way _ _, _, h => h
  | .addr _, _, h => h
  | .len _, _, h => h
  | .off _, _, h => h
  | .size _, _, h => h
  | .entry _ _, _, h => h
  | .inside _ _ _, _, h => h
  | .guarded _ _ _ _, _, h => h
  | .masked _ _ _ _, _, h => h
  | .arr _, _, h => h
  | .any, _, h => h
  | .kept _, _, h => h

/-- The machine takes the JUMPI when the parameter is not zero and passes it
    when it is; either way the matching state describes it. -/
theorem cfork_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {k : Nat} {s t f : CState} {m : Machine} (hs : StateOk μ cd L env g s m) (h : cfork c k s = some (t, f)) :
    ∃ m', step cd c.code m = .next m' ∧
      ((env k ≠ 0 ∧ StateOk μ cd L env g t m') ∨ (env k = 0 ∧ StateOk μ cd L env g f m')) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold cfork at h
  split at h
  · rename_i len hi
    simp only at h
    split at h
    · rename_i d j tl
      split at h
      · rename_i hcond
        obtain ⟨hj, hd⟩ := hcond
        subst hj
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
        obtain ⟨vc, sl1, rfl, hvc, ht⟩ := rel_cons hs1
        have hv : vc = env j := hvc.1
        have hdec := instr_decode hc hi
        by_cases hz : vc = 0
        · refine ⟨⟨mpc + len, sl1, mem⟩, by simp [step, hdec, execI, hz], Or.inr ⟨by omega, rfl, ?_, hmem⟩⟩
          exact rel_map (toZero_ok (by omega)) tl sl1 ht
        · refine ⟨⟨d, sl1, mem⟩, by simp [step, hdec, execI, hz, dest_sound hc hd], Or.inl ⟨by omega, rfl, ?_, hmem⟩⟩
          exact rel_map (toPos_ok (by omega)) tl sl1 ht
      · cases h
    · cases h
  · cases h

/-- FORK. Checked steps up to a JUMPI on parameter `k`: what holds from the
    taken state when `k` is not zero and from the other when it is, holds from here. -/
theorem fork_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n k : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkOk μ c n a k taken fall w = true) {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (kT : env k ≠ 0 → ∀ m', StateOk μ cd L env g taken m' → Reaches cd c.code m' out)
    (kF : env k = 0 → ∀ m', StateOk μ cd L env g fall m' → Reaches cd c.code m' out) :
    Reaches cd c.code m out := by
  unfold forkOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine crun_at hc (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cfork_sound hc hs' hf
      rcases hcase with ⟨hk, ht⟩ | ⟨hk, hf'⟩
      · exact reaches_next hstep (kT hk m'' ht)
      · exact reaches_next hstep (kF hk m'' hf')
    · cases h
  · cases h

theorem all2_rel {α β γ : Type} {p : α → β → Bool} {R : β → γ → Prop} {R' : α → γ → Prop}
    (hp : ∀ a b v, p a b = true → R b v → R' a v) :
    ∀ (as : List α) (bs : List β) (vs : List γ), all2 p as bs = true → Rel R bs vs → Rel R' as vs
  | [], [], [], _, _ => by simp [Rel]
  | [], [], _ :: _, _, h => by simp [Rel] at h
  | [], _ :: _, _, h, _ => by simp [all2] at h
  | _ :: _, [], _, h, _ => by simp [all2] at h
  | _ :: _, _ :: _, [], _, h => by simp [Rel] at h
  | a :: as, b :: bs, v :: vs, h, hr => by
      simp only [all2, Bool.and_eq_true] at h
      exact ⟨hp a b v h.1 hr.1, all2_rel hp as bs vs h.2 hr.2⟩

/-! ### A branch on a node's value -/

/-- What a path knows about a condition: it took the branch for nonzero, or the other. -/
def Chosen (v : Nat) : Bool → Prop
  | true => v ≠ 0
  | false => v = 0

theorem cforkVal_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {x : Nat} {s t f : CState} {m : Machine} (hs : StateOk μ cd L env g s m)
    (h : cforkVal μ c x s = some (t, f)) :
    ∃ m', step cd c.code m = .next m' ∧
      ((Chosen (den μ cd L env g x) true ∧ StateOk μ cd L env g t m') ∨
        (Chosen (den μ cd L env g x) false ∧ StateOk μ cd L env g f m')) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold cforkVal at h
  split at h
  · rename_i len hi
    simp only at h
    split at h
    · rename_i d a tl
      split at h
      · rename_i hcond
        obtain ⟨hex, hd⟩ := hcond
        cases h
        obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
        obtain ⟨vc, sl1, rfl, hvc, ht⟩ := rel_cons hs1
        have hv : vc = den μ cd L env g x := (exactIs_sound hc hvc hex).1
        have hdec := instr_decode hc hi
        by_cases hz : vc = 0
        · exact ⟨⟨mpc + len, sl1, mem⟩, by simp [step, hdec, execI, hz], Or.inr ⟨by rw [← hv]; exact hz, rfl, ht, hmem⟩⟩
        · exact ⟨⟨d, sl1, mem⟩, by simp [step, hdec, execI, hz, dest_sound hc hd],
            Or.inl ⟨by rw [← hv]; exact hz, rfl, ht, hmem⟩⟩
      · cases h
    · cases h
  · cases h

/-- BRANCH. Checked steps up to a JUMPI on node `x`: what holds from the taken
    state when `x` is not zero and from the other when it is, holds from here.
    Two branches join by ending in the same state and sharing what follows. -/
theorem forkVal_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n x : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkValOk μ c n a x taken fall w = true) {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (kT : Chosen (den μ cd L env g x) true → ∀ m', StateOk μ cd L env g taken m' → Reaches cd c.code m' out)
    (kF : Chosen (den μ cd L env g x) false → ∀ m', StateOk μ cd L env g fall m' → Reaches cd c.code m' out) :
    Reaches cd c.code m out := by
  unfold forkValOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine crun_at hc (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cforkVal_sound hc hs' hf
      rcases hcase with ⟨hk, ht⟩ | ⟨hk, hf'⟩
      · exact reaches_next hstep (kT hk m'' ht)
      · exact reaches_next hstep (kF hk m'' hf')
    · cases h
  · cases h

theorem slotChoose_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {x : Nat} {nz : Bool} (hfact : Chosen (den μ cd L env g x) nz) (b a : Tag) (v : Nat)
    (h : slotChoose μ c x nz b a = true) (ha : TagOk μ cd L env g a v) : TagOk μ cd L env g b v := by
  simp only [slotChoose, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact ha
  · split at h
    · rename_i o
      split at h
      · rename_i x' t e hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hx, hlt⟩, harm⟩ := h
        subst hx
        obtain ⟨hval, hw⟩ := exactIs_sound hc ha harm
        refine ⟨?_, hw⟩
        rw [den_ite μ cd L env g (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2]
        cases nz with
        | true =>
          have hne : den μ cd L env g x' ≠ 0 := hfact
          simp only [if_true] at hval
          rw [if_neg hne]
          exact hval
        | false =>
          have he : den μ cd L env g x' = 0 := hfact
          have hval' : v = den μ cd L env g e := by simpa using hval
          rw [if_pos he]
          exact hval'
      · cases h
    · cases h

/-- CHOOSE. On a path that knows which way the condition went, the arm it
    computed is the `ite` node. -/
theorem choose_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {x : Nat} {nz : Bool} (hfact : Chosen (den μ cd L env g x) nz) {a b : CState}
    {m : Machine} (h : chooseOk μ c x nz a b = true) (hm : StateOk μ cd L env g a m) : StateOk μ cd L env g b m := by
  simp only [chooseOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpc, hslots⟩, hmem⟩ := h
  obtain ⟨mpc, mst, mmem⟩ := hm
  refine ⟨by rw [mpc, hpc], all2_rel (slotChoose_sound hc hfact) _ _ _ hslots mst, ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp hmem with he | hsub
  · rw [of_decide_eq_true he]
    exact mmem
  · exact memOk_sub hsub mmem

/-- SEGMENT. An accepted segment carries any machine its first state describes
    to one its last state describes; what holds from there holds from here. -/
theorem seg_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a b : CState} {w : List Nat} (h : segOk μ c n a b w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (k : ∀ m', StateOk μ cd L env g b m' → Reaches cd c.code m' out) : Reaches cd c.code m out := by
  unfold segOk at h
  split at h
  · rename_i s hrun
    have : s = b := by simpa using h
    subst this
    exact crun_at hc k n a w m hm hrun
  · cases h

/-! ### The same rules, for whatever holds of a machine where it holds of the next

A function's code is checked with only its own slots of the stack known,
and what lies under them is the caller's. So the rules are also stated for
any set of machines `Q` that holds of a machine where it holds of the one
a step later: `Reaches` an outcome is one such set, and so is, for a
function, reaching it with the caller's slots under the stack. -/

/-- A proved transition that also works with arbitrary hidden stack slots.
    This lets a nested invocation compose through loops and local frames. -/
def Through (cd : Call) (code : List Nat) (m n : Machine) : Prop :=
  ∀ (below : List Nat) out,
    Reaches cd code { n with stack := n.stack ++ below } out →
    Reaches cd code { m with stack := m.stack ++ below } out

structure Back (cd : Call) (code : List Nat) (Q : Machine → Prop) : Prop where
  next : ∀ m m', step cd code m = .next m' → Q m' → Q m
  through : ∀ m m', Through cd code m m' → Q m' → Q m

instance {cd code Q} : CoeFun (Back cd code Q)
    (fun _ => ∀ m m', step cd code m = .next m' → Q m' → Q m) := ⟨Back.next⟩

theorem back_reaches (cd : Call) (code : List Nat) (out : Outcome) : Back cd code (fun m => Reaches cd code m out) :=
  ⟨fun _ _ h r => reaches_next h r, fun _ _ h => by simpa using h [] out⟩

theorem crun_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q) {b : CState}
    (k : ∀ m', StateOk μ cd L env g b m' → Q m') :
    ∀ (n : Nat) (s : CState) (w : List Nat) (m : Machine),
      StateOk μ cd L env g s m → crun μ c n s w = .at b → Q m
  | 0, s, _, m, hs, h => by
      simp only [crun] at h
      cases h
      exact k m hs
  | n + 1, s, w, m, hs, h => by
      simp only [crun] at h
      split at h
      · rename_i s' w' hstep
        obtain ⟨m', hm', hs'⟩ := cstep_next hc hs hstep
        exact hQ m m' hm' (crun_to hc hQ k n s' w' m' hs' h)
      · cases h
      · cases h

theorem seg_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n : Nat} {a b : CState} {w : List Nat} (h : segOk μ c n a b w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m)
    (k : ∀ m', StateOk μ cd L env g b m' → Q m') : Q m := by
  unfold segOk at h
  split at h
  · rename_i s hrun
    have : s = b := by simpa using h
    subst this
    exact crun_to hc hQ k n a w m hm hrun
  · cases h

theorem fork_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n k : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkOk μ c n a k taken fall w = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : env k ≠ 0 → ∀ m', StateOk μ cd L env g taken m' → Q m')
    (kF : env k = 0 → ∀ m', StateOk μ cd L env g fall m' → Q m') : Q m := by
  unfold forkOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine crun_to hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cfork_sound hc hs' hf
      rcases hcase with ⟨hk, ht⟩ | ⟨hk, hf'⟩
      · exact hQ _ _ hstep (kT hk m'' ht)
      · exact hQ _ _ hstep (kF hk m'' hf')
    · cases h
  · cases h

theorem forkVal_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n x : Nat} {a taken fall : CState} {w : List Nat}
    (h : forkValOk μ c n a x taken fall w = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (kT : Chosen (den μ cd L env g x) true → ∀ m', StateOk μ cd L env g taken m' → Q m')
    (kF : Chosen (den μ cd L env g x) false → ∀ m', StateOk μ cd L env g fall m' → Q m') : Q m := by
  unfold forkValOk at h
  split at h
  · rename_i s hrun
    split at h
    · rename_i t f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine crun_to hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun
      obtain ⟨m'', hstep, hcase⟩ := cforkVal_sound hc hs' hf
      rcases hcase with ⟨hk, ht⟩ | ⟨hk, hf'⟩
      · exact hQ _ _ hstep (kT hk m'' ht)
      · exact hQ _ _ hstep (kF hk m'' hf')
    · cases h
  · cases h

/-! ### A jump to one of several places -/

theorem all_nth {p : Nat → Bool} : ∀ (ds : List Nat) (d : Nat), ds.all p = true → d < ds.length → p (nth ds d) = true
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, hall, _ => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      exact hall.1
  | _ :: ds, d + 1, hall, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hall
      exact all_nth ds d hall.2 (by simpa using h)

theorem nth?_map_at {β : Type} (f : Nat → β) : ∀ (ds : List Nat) (d : Nat), d < ds.length →
    nth? (ds.map f) d = some (f (nth ds d))
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ds, d + 1, h => nth?_map_at f ds d (by simpa using h)

/-- The machine takes the JUMP to the place for the node's value, and the
    state for that value describes it. -/
theorem cways_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s : CState} {sel : Nat} {states : List CState} {m : Machine}
    (hs : StateOk μ cd L env g s m) (h : cways c s = some (sel, states)) :
    ∃ m' st, step cd c.code m = .next m' ∧ m'.mem = m.mem ∧
      nth? states (min (den μ cd L env g sel) (states.length - 1)) = some st ∧ StateOk μ cd L env g st m' := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold cways at h
  split at h
  · rename_i len sel' ds t hi htags
    simp only at htags
    subst htags
    split at h
    · rename_i hall
      cases h
      obtain ⟨v, sl, rfl, hv, hrest⟩ := rel_cons hst
      obtain ⟨hpos, hval, _⟩ := hv
      have hlt : min (den μ cd L env g sel) (ds.length - 1) < ds.length := by omega
      have hdest := all_nth ds _ hall hlt
      rw [List.length_map]
      refine ⟨⟨nth ds (min (den μ cd L env g sel) (ds.length - 1)), sl, mem⟩,
        ⟨nth ds (min (den μ cd L env g sel) (ds.length - 1)), t, mt⟩, ?_, rfl,
        nth?_map_at _ ds _ hlt, rfl, hrest, hmem⟩
      simp [step, instr_decode hc hi, execI, hval, dest_sound hc hdest]
    · cases h
  · cases h

/-- What is to hold from each of the states a jump leads to: of the first
    for the value `v`, of the next for `v + 1`, and so on. -/
def Ways (P : Nat → CState → Prop) : Nat → List CState → Prop
  | _, [] => True
  | v, st :: rest => P v st ∧ Ways P (v + 1) rest

theorem Ways.at {P : Nat → CState → Prop} : ∀ (states : List CState) (v d : Nat) (st : CState),
    Ways P v states → nth? states d = some st → P (v + d) st
  | [], _, _, _, _, h => by simp [nth?] at h
  | s :: _, v, 0, st, hw, h => by
      have : s = st := by simpa [nth?] using h
      subst this
      exact hw.1
  | _ :: rest, v, d + 1, st, hw, h => by
      have := Ways.at rest (v + 1) d st hw.2 (by simpa [nth?] using h)
      rwa [show v + 1 + d = v + (d + 1) by omega] at this

/-- WAYS. A JUMP to a place that is one of a few, by a node: what holds
    from the state at each, where the node's value leads there, holds
    from here. The state numbered `v` is where the node is `v`, and the
    last where it is that or more (`way_is`, `way_past`). Said of any set
    of machines that goes back a step. -/
theorem ways_to [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {Q : Machine → Prop} (hQ : Back cd c.code Q)
    {n sel : Nat} {a at_ : CState} {states : List CState} {w : List Nat}
    (h : waysOk μ c n a at_ sel states w = true) {m : Machine} (hm : StateOk μ cd L env g a m)
    (k : Ways (fun v st => min (den μ cd L env g sel) (states.length - 1) = v →
      ∀ m', StateOk μ cd L env g st m' → Q m') 0 states) : Q m := by
  unfold waysOk at h
  split at h
  · rename_i s hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hways⟩ := h
    refine crun_to hc hQ (b := s) (fun m' hs' => ?_) n a w m hm hrun
    obtain ⟨m'', st, hstep, _, hnth, hst⟩ := cways_sound hc hs' hways
    have hk := Ways.at states 0 _ st k hnth
    rw [Nat.zero_add] at hk
    exact hQ _ _ hstep (hk rfl m'' hst)
  · cases h

/-- The same of reaching an outcome. -/
theorem ways_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n sel : Nat} {a at_ : CState} {states : List CState} {w : List Nat}
    (h : waysOk μ c n a at_ sel states w = true) {m : Machine} (hm : StateOk μ cd L env g a m) {out : Outcome}
    (k : Ways (fun v st => min (den μ cd L env g sel) (states.length - 1) = v →
      ∀ m', StateOk μ cd L env g st m' → Reaches cd c.code m' out) 0 states) : Reaches cd c.code m out :=
  ways_to hc (back_reaches cd c.code out) h hm k

/-- At a state before the last, the node is that state's number. -/
theorem way_is {d n v : Nat} (h : min d n = v) (hv : v < n) : d = v := by omega

/-- At the last, it is that or more. -/
theorem way_past {d n v : Nat} (h : min d n = v) (hv : n ≤ v) : n ≤ d := by omega

/-- A node that says whether another equals a number is 1 where it does and 0 where not. -/
theorem eqNum_den {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {e sel k : Nat}
    (h : eqNum c e sel k = true) : den μ cd L env g e = if den μ cd L env g sel = k then 1 else 0 := by
  unfold eqNum at h
  split at h
  · rename_i a b hn
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hlt, hcase⟩ := h
    have hd := den_op μ cd L env g (ctx_node hc hn) ⟨hlt.1, hlt.2, trivial⟩
    simp only [List.map, Op.eval] at hd
    rcases hcase with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · rw [hd, isNum_sound hc hb]
    · rw [hd, isNum_sound hc ha]
      by_cases hk : den μ cd L env g b = k
      · rw [if_pos hk, if_pos hk.symm]
      · rw [if_neg hk, if_neg (fun h' => hk h'.symm)]
  · cases h

/-- On the way where the node is the number, the test took its branch. -/
theorem eqNum_hit {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {e sel k v : Nat}
    (h : eqNum c e sel k = true) (hv : den μ cd L env g sel = v) (hk : v = k) :
    Chosen (den μ cd L env g e) true := by
  rw [eqNum_den hc h, if_pos (hv.trans hk)]
  exact Nat.one_ne_zero

/-- And on a way where it is another, the other. -/
theorem eqNum_miss {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {e sel k v : Nat}
    (h : eqNum c e sel k = true) (hv : den μ cd L env g sel = v) (hk : v ≠ k) :
    Chosen (den μ cd L env g e) false := by
  rw [eqNum_den hc h, if_neg (fun h' => hk (hv.symm.trans h'))]
  rfl

/-- And where the node is past every number tested. -/
theorem eqNum_past {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {e sel k n : Nat}
    (h : eqNum c e sel k = true) (hv : n ≤ den μ cd L env g sel) (hk : k < n) :
    Chosen (den μ cd L env g e) false := by
  rw [eqNum_den hc h, if_neg (by omega)]
  rfl

/-- LAST SEGMENT. An accepted final segment returns the kernel's output values. -/


theorem last_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w : List Nat} (h : lastOk μ c n a w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) :
    Reaches cd c.code m (.returns (c.outs.map (den μ cd L env g))) := by
  unfold lastOk at h
  split at h
  · rename_i hrun
    exact crun_done hc n a w m hm hrun
  · cases h

/-! ### Requirements -/

/-- Every requirement in the list is known to hold. -/
def Held (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List (Nat × List Nat) → Prop
  | [] => True
  | (r, _) :: reqs => den μ cd L env g r ≠ 0 ∧ Held μ cd L env g reqs

theorem Held.nil {cd : Call} {L : Loops} {env : Env} {g : List Node} : Held μ cd L env g [] := trivial

theorem Held.cons {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List (Nat × List Nat)} (hr : Chosen (den μ cd L env g r) true) (h : Held μ cd L env g reqs) :
    Held μ cd L env g ((r, data) :: reqs) := ⟨hr, h⟩

theorem outcomeOf_held {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs : List Nat} :
    ∀ {reqs : List (Nat × List Nat)}, Held μ cd L env g reqs →
      outcomeOf μ cd L env g outs (upReqs reqs) = .returns (outs.map (den μ cd L env g))
  | [], _ => outcomeOf_nil ..
  | (r, _) :: reqs, ⟨hr, hrest⟩ => by
      rw [outcomeOf_cons, if_neg hr]
      exact outcomeOf_held hrest

/-- The first requirement that fails is one whose data is `data`: those before
    it are known to hold. -/
def FailsAt (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List (Nat × List Nat) → List Nat → Prop
  | [], _ => False
  | (r, d) :: reqs, data =>
    (den μ cd L env g r = 0 ∧ d = data) ∨ (den μ cd L env g r ≠ 0 ∧ FailsAt μ cd L env g reqs data)

theorem FailsAt.here {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List (Nat × List Nat)} (hr : Chosen (den μ cd L env g r) false) :
    FailsAt μ cd L env g ((r, data) :: reqs) data := Or.inl ⟨hr, rfl⟩

theorem FailsAt.skip {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {d data : List Nat}
    {reqs : List (Nat × List Nat)} (hr : Chosen (den μ cd L env g r) true) (h : FailsAt μ cd L env g reqs data) :
    FailsAt μ cd L env g ((r, d) :: reqs) data := Or.inr ⟨hr, h⟩

theorem outcomeOf_failsAt {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs data : List Nat} :
    ∀ {reqs : List (Nat × List Nat)}, FailsAt μ cd L env g reqs data →
      outcomeOf μ cd L env g outs (upReqs reqs) = .reverts data
  | [], h => nomatch h
  | (r, d) :: reqs, h => by
      rcases h with ⟨hz, rfl⟩ | ⟨hnz, hrest⟩
      · rw [outcomeOf_cons, if_pos hz]
      · rw [outcomeOf_cons, if_neg hnz]
        exact outcomeOf_failsAt hrest

/-- LAST SEGMENT of a kernel with requirements, each known to hold on this
    path: returning the outputs is the kernel's outcome. -/
theorem last_held [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w : List Nat} (h : lastOk μ c n a w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) {reqs : List (Nat × List Nat)} (hr : Held μ cd L env g reqs) :
    Reaches cd c.code m (outcomeOf μ cd L env g c.outs (upReqs reqs)) := by
  rw [outcomeOf_held hr]
  exact last_sound hc h hm

theorem readLits_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {mt : List Seg}
    {mem : Nat → Nat} (hm : MemOk μ cd L env g mt mem) :
    ∀ (n off : Nat) (ws : List Nat), readLits mt off n = some ws → readWords mem off n = ws
  | 0, _, ws, h => by simpa [readLits, readWords] using h
  | n + 1, off, ws, h => by
      simp only [readLits] at h
      split at h
      · rename_i w ws' hl hr
        cases h
        have hv : loadWord mem off = w := mem_lookup mt mem off _ hm hl
        simp [readWords, hv, readLits_sound hm n (off + 32) ws' hr]
      · cases h

theorem crevert_sound {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {s : CState} {m : Machine} {data : List Nat} (hs : StateOk μ cd L env g s m) (h : crevert c s = some data) :
    step cd c.code m = .done (.reverts data) := by
  obtain ⟨spc, tags, mt⟩ := s
  obtain ⟨mpc, st, mem⟩ := m
  obtain ⟨hpc, hst, hmem⟩ := hs
  simp only at hpc hst hmem
  subst hpc
  unfold crevert at h
  split at h
  · rename_i len hi
    simp only at h
    split at h
    · rename_i o k t
      obtain ⟨sl, rfl, hs1⟩ := rel_lit hst
      obtain ⟨sl1, rfl, _⟩ := rel_lit hs1
      split at h
      · rename_i hk
        cases h
        simp [step, instr_decode hc hi, execI, hk, bytesAt]
      · rename_i hk
        split at h
        · rename_i ho
          split at h
          · rename_i ws hread
            cases h
            rw [← readLits_sound hmem _ _ _ hread, ← bytesAt_words, bytesAt_take mem o (by omega)]
            simp [step, instr_decode hc hi, execI]
          · cases h
        · cases h
    · cases h
  · cases h

/-- REVERT. Checked steps up to a REVERT: the machine reverts with the data
    the checker read there. -/
theorem revert_sound [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w data : List Nat} (h : revertOk μ c n a w data = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) : Reaches cd c.code m (.reverts data) := by
  unfold revertOk at h
  split at h
  · rename_i s hrun
    have hdata : crevert c s = some data := by simpa using h
    exact crun_at hc (b := s) (fun m' hs' => reaches_done (crevert_sound hc hs' hdata)) n a w m hm hrun
  · cases h

/-- On a path where the first requirement to fail has this data, reverting
    with it is the kernel's outcome. -/
theorem revert_at {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs data : List Nat}
    {reqs : List (Nat × List Nat)} (hf : FailsAt μ cd L env g reqs data) {code : List Nat} {m : Machine}
    (h : Reaches cd code m (.reverts data)) : Reaches cd code m (outcomeOf μ cd L env g outs (upReqs reqs)) := by
  rw [outcomeOf_failsAt hf]
  exact h

/-! ### Requirements of a kernel whose loop may fail

A kernel asks of such a loop that it did not fail (`Req.ran`, `Req.ranIf`),
among its requirements. `Asked` and `Refused` are `Held` and `FailsAt`
for that list. -/

/-- The loop node `r` names did not fail. -/
def Ran (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (r : Nat) : Prop :=
  (nodeAt g r).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) = none

/-- It failed with these bytes. -/
def Failed (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) (r : Nat) (data : List Nat) : Prop :=
  (nodeAt g r).bind (failureAt L (eval μ cd L env g).1 (eval μ cd L env g).2) = some data

/-- A loop of words whose turns are done did not fail. -/
theorem ran_done {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x b count : Nat}
    {init : List Nat} {out : Out} (hn : c.node x = some (.loop b count init [] out)) {e : Ended} {σ : St}
    (h : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩ = e) (he : e = .done σ) :
    Ran μ cd L env g x := by
  rw [Ran, failure_loop μ cd L env g (ctx_node hc hn), h, he]; rfl

/-- One whose turns failed did, with their bytes. -/
theorem failed_with {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) {x b count : Nat}
    {init : List Nat} {out : Out} (hn : c.node x = some (.loop b count init [] out)) {e : Ended} {data : List Nat}
    (h : L.turned b (den μ cd L env g count) ⟨init.map (den μ cd L env g), []⟩ = e) (he : e = .failed data) :
    Failed μ cd L env g x data := by
  rw [Failed, failure_loop μ cd L env g (ctx_node hc hn), h, he]; rfl

/-- Everything the list asks is known to hold. -/
def Asked (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List Req → Prop
  | [] => True
  | .nonzero r _ _ :: reqs => den μ cd L env g r ≠ 0 ∧ Asked μ cd L env g reqs
  | .ran r :: reqs => Ran μ cd L env g r ∧ Asked μ cd L env g reqs
  | .ranIf c r :: reqs => (den μ cd L env g c = 0 ∨ Ran μ cd L env g r) ∧ Asked μ cd L env g reqs

theorem Asked.nil {cd : Call} {L : Loops} {env : Env} {g : List Node} : Asked μ cd L env g [] := trivial

theorem Asked.cons {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data args : List Nat}
    {reqs : List Req} (hr : Chosen (den μ cd L env g r) true) (h : Asked μ cd L env g reqs) :
    Asked μ cd L env g (.nonzero r data args :: reqs) := ⟨hr, h⟩

theorem Asked.ran {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {reqs : List Req}
    (hr : Ran μ cd L env g r) (h : Asked μ cd L env g reqs) : Asked μ cd L env g (.ran r :: reqs) := ⟨hr, h⟩

/-- A loop asked under a node that is zero is not asked. -/
theorem Asked.skip {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {reqs : List Req}
    (hc : Chosen (den μ cd L env g c) false) (h : Asked μ cd L env g reqs) :
    Asked μ cd L env g (.ranIf c r :: reqs) := ⟨Or.inl hc, h⟩

theorem Asked.ranIf {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {reqs : List Req}
    (hr : Ran μ cd L env g r) (h : Asked μ cd L env g reqs) : Asked μ cd L env g (.ranIf c r :: reqs) := ⟨Or.inr hr, h⟩

/-- A loop asked under a node, known not to be asked or not to have failed. -/
theorem Asked.passed {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {reqs : List Req}
    (hr : den μ cd L env g c = 0 ∨ Ran μ cd L env g r) (h : Asked μ cd L env g reqs) :
    Asked μ cd L env g (.ranIf c r :: reqs) := ⟨hr, h⟩

theorem outcomeOf_asked {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs : List Nat} :
    ∀ {reqs : List Req}, Asked μ cd L env g reqs → outcomeOf μ cd L env g outs reqs = .returns (outs.map (den μ cd L env g))
  | [], _ => outcomeOf_nil ..
  | .nonzero r _ _ :: reqs, ⟨hr, hrest⟩ => by
      have ih := outcomeOf_asked (outs := outs) hrest
      have hr' : ¬ nth (eval μ cd L env g).1 r = 0 := hr
      simp only [outcomeOf, firstFailure, hr', if_false] at ih ⊢
      exact ih
  | .ran r :: reqs, ⟨hr, hrest⟩ => by
      have ih := outcomeOf_asked (outs := outs) hrest
      simp only [outcomeOf, firstFailure, Ran] at ih hr ⊢
      rw [hr]
      exact ih
  | .ranIf c r :: reqs, ⟨hr, hrest⟩ => by
      have ih := outcomeOf_asked (outs := outs) hrest
      simp only [outcomeOf, firstFailure, Ran] at ih hr ⊢
      rcases hr with hc | hr
      · have hc' : nth (eval μ cd L env g).1 c = 0 := hc
        rw [if_pos hc']
        exact ih
      · by_cases hc' : nth (eval μ cd L env g).1 c = 0
        · rw [if_pos hc']
          exact ih
        · rw [if_neg hc', hr]
          exact ih

/-- The first thing asked that does not hold fails with `data`: what is
    asked before it is known to hold. -/
def Refused (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : List Req → List Nat → Prop
  | [], _ => False
  | .nonzero r d args :: reqs, data =>
    (den μ cd L env g r = 0 ∧ d ++ args.flatMap (fun a => wordBytes (den μ cd L env g a)) = data) ∨
      (den μ cd L env g r ≠ 0 ∧ Refused μ cd L env g reqs data)
  | .ran r :: reqs, data => Failed μ cd L env g r data ∨ (Ran μ cd L env g r ∧ Refused μ cd L env g reqs data)
  | .ranIf c r :: reqs, data =>
    (den μ cd L env g c ≠ 0 ∧ Failed μ cd L env g r data) ∨
      ((den μ cd L env g c = 0 ∨ Ran μ cd L env g r) ∧ Refused μ cd L env g reqs data)

theorem Refused.here {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List Req} (hr : Chosen (den μ cd L env g r) false) :
    Refused μ cd L env g (.nonzero r data [] :: reqs) data := Or.inl ⟨hr, by simp⟩

theorem Refused.skip {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {d args data : List Nat}
    {reqs : List Req} (hr : Chosen (den μ cd L env g r) true) (h : Refused μ cd L env g reqs data) :
    Refused μ cd L env g (.nonzero r d args :: reqs) data := Or.inr ⟨hr, h⟩

theorem Refused.failed {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List Req} (hr : Failed μ cd L env g r data) : Refused μ cd L env g (.ran r :: reqs) data := Or.inl hr

theorem Refused.ran {cd : Call} {L : Loops} {env : Env} {g : List Node} {r : Nat} {data : List Nat}
    {reqs : List Req} (hr : Ran μ cd L env g r) (h : Refused μ cd L env g reqs data) :
    Refused μ cd L env g (.ran r :: reqs) data := Or.inr ⟨hr, h⟩

theorem Refused.failedIf {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {data : List Nat}
    {reqs : List Req} (hc : Chosen (den μ cd L env g c) true) (hr : Failed μ cd L env g r data) :
    Refused μ cd L env g (.ranIf c r :: reqs) data := Or.inl ⟨hc, hr⟩

theorem Refused.unasked {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {data : List Nat}
    {reqs : List Req} (hc : Chosen (den μ cd L env g c) false) (h : Refused μ cd L env g reqs data) :
    Refused μ cd L env g (.ranIf c r :: reqs) data := Or.inr ⟨Or.inl hc, h⟩

theorem Refused.ranIf {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {data : List Nat}
    {reqs : List Req} (hr : Ran μ cd L env g r) (h : Refused μ cd L env g reqs data) :
    Refused μ cd L env g (.ranIf c r :: reqs) data := Or.inr ⟨Or.inr hr, h⟩

theorem Refused.passed {cd : Call} {L : Loops} {env : Env} {g : List Node} {c r : Nat} {data : List Nat}
    {reqs : List Req} (hr : den μ cd L env g c = 0 ∨ Ran μ cd L env g r) (h : Refused μ cd L env g reqs data) :
    Refused μ cd L env g (.ranIf c r :: reqs) data := Or.inr ⟨hr, h⟩

theorem outcomeOf_refused {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs data : List Nat} :
    ∀ {reqs : List Req}, Refused μ cd L env g reqs data → outcomeOf μ cd L env g outs reqs = .reverts data
  | [], h => nomatch h
  | .nonzero r d args :: reqs, h => by
      rcases h with ⟨hz, rfl⟩ | ⟨hnz, hrest⟩
      · have hz' : nth (eval μ cd L env g).1 r = 0 := hz
        simp only [outcomeOf, firstFailure, hz', if_true, den]
      · have ih := outcomeOf_refused (outs := outs) hrest
        have hnz' : ¬ nth (eval μ cd L env g).1 r = 0 := hnz
        simp only [outcomeOf, firstFailure, hnz', if_false] at ih ⊢
        exact ih
  | .ran r :: reqs, h => by
      rcases h with hf | ⟨hr, hrest⟩
      · simp only [outcomeOf, firstFailure, Failed] at hf ⊢
        rw [hf]
      · have ih := outcomeOf_refused (outs := outs) hrest
        simp only [outcomeOf, firstFailure, Ran] at ih hr ⊢
        rw [hr]
        exact ih
  | .ranIf c r :: reqs, h => by
      rcases h with ⟨hc, hf⟩ | ⟨hr, hrest⟩
      · have hc' : ¬ nth (eval μ cd L env g).1 c = 0 := hc
        simp only [outcomeOf, firstFailure, Failed, hc', if_false] at hf ⊢
        rw [hf]
      · have ih := outcomeOf_refused (outs := outs) hrest
        simp only [outcomeOf, firstFailure, Ran] at ih hr ⊢
        rcases hr with hc | hr
        · have hc' : nth (eval μ cd L env g).1 c = 0 := hc
          rw [if_pos hc']
          exact ih
        · by_cases hc' : nth (eval μ cd L env g).1 c = 0
          · rw [if_pos hc']
            exact ih
          · rw [if_neg hc', hr]
            exact ih

/-- LAST SEGMENT of a kernel that asks, everything asked known to hold on
    this path. -/
theorem last_asked [Modulus μ] {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c)
    {n : Nat} {a : CState} {w : List Nat} (h : lastOk μ c n a w = true)
    {m : Machine} (hm : StateOk μ cd L env g a m) {reqs : List Req} (hr : Asked μ cd L env g reqs) :
    Reaches cd c.code m (outcomeOf μ cd L env g c.outs reqs) := by
  rw [outcomeOf_asked hr]
  exact last_sound hc h hm

/-- On a path where the first thing asked that does not hold fails with
    this data, reverting with it is the kernel's outcome. -/
theorem revert_asked {cd : Call} {L : Loops} {env : Env} {g : List Node} {outs data : List Nat}
    {reqs : List Req} (hf : Refused μ cd L env g reqs data) {code : List Nat} {m : Machine}
    (h : Reaches cd code m (.reverts data)) : Reaches cd code m (outcomeOf μ cd L env g outs reqs) := by
  rw [outcomeOf_refused hf]
  exact h

/-- A REVERT in a turn of a loop that the kernel asks about: where the
    loop then fails with what the code reverts with, and that is the
    kernel's outcome, the outcome is reached. -/
theorem revert_in {cd : Call} {code : List Nat} {m : Machine} {data : List Nat} {out : Outcome}
    (hout : out = .reverts data) (h : Reaches cd code m (.reverts data)) : Reaches cd code m out := by
  rw [hout]
  exact h

/-- The machine starts as the first checker state says: at offset 0, empty. -/
theorem start_ok (μ : Nat) (cd : Call) (L : Loops) (env : Env) (g : List Node) : StateOk μ cd L env g ⟨0, [], []⟩ ⟨0, [], fun _ => 0⟩ :=
  ⟨rfl, by simp [Rel], memOk_nil' _⟩

end Adder.Kernel
