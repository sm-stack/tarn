import Adder.Surface.PlainProps
import Adder.Surface.Helpers

namespace Adder.Swar

abbrev Pack4x64 := Nat
abbrev Pack8x32 := Nat
abbrev Pack16x16 := Nat
abbrev Bin256 := Nat

/-- Specification. Lane zero occupies the least significant bits.
    Supply digits below 2^b. Only indices below n are read. -/
def pack (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + 2^b * pack b n (fun i => f (i+1))

def lane (b x i : Nat) := x / 2^(b*i) % 2^b
def Bounded (n m : Nat) (f : Nat → Nat) := ∀ i, i < n → f i < m
def InRange (b n p x : Nat) := Bounded n p (lane b x)

/-- The multiplier with one bit set per lane is shared by all splats. -/
def ones (b n : Nat) := pack b n (fun _ => 1)
def broadcast (b n v : Nat) := wmul (ones b n) v

/-- Extract d high bits after dropping s low bits in each lane. -/
def high (b n s d x : Nat) := wand (wshr s x) (broadcast b n (2^d - 1))

/-- Check the original guard bits before relying on a carry-free addition. -/
def inRange (k n p x : Nat) :=
  let flags := high (k+1) n k 1
  wand (wiszero (flags x))
    (wiszero (flags (wadd x (broadcast (k+1) n (wsub (2^k) p)))))

namespace Proof
variable {b n x y p i : Nat} {f g : Nat → Nat}

theorem pack_lt (h : Bounded n (2^b) f) : pack b n f < 2^(b*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have ht := ih (f := fun i => f (i+1)) (fun i hi => h _ (by omega))
    have hl := h 0 (by omega)
    rw [pack, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2^(b*n))]
    have := Nat.mul_le_mul_left (2^b) ht
    rw [Nat.mul_succ] at this
    omega

theorem lane_pack (h : Bounded n (2^b) f) (hi : i < n) :
    lane b (pack b n f) i = f i := by
  unfold lane
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have hl := h 0 (by omega)
    rw [pack]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (b*i), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl, Nat.zero_add]
      exact ih (f := fun i => f (i+1)) (fun j hj => h _ (by omega)) (by omega)

theorem digits (b n x : Nat) : Bounded n (2^b) (lane b x) :=
  fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)

theorem pack_lane (hx : x < 2^(b*n)) : pack b n (lane b x) = x := by
  induction n generalizing x with
  | zero => simp [pack] at *; omega
  | succ n ih =>
    have e : (fun i => lane b x (i+1)) = lane b (x / 2^b) := by
      funext i
      simp only [lane, Nat.mul_succ, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_comm (2^b)]
    rw [pack, e, ih (by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; rwa [Nat.mul_succ, Nat.pow_add] at hx)]
    simpa [lane] using Nat.mod_add_div x (2^b)

theorem word (layout : b*n = 256) (h : Bounded n (2^b) f) : pack b n f < 2^256 :=
  layout ▸ pack_lt h

theorem ofWord (layout : b*n = 256) (hx : x < 2^256) : pack b n (lane b x) = x :=
  pack_lane (by rwa [layout])

theorem congrPack (b : Nat) (h : ∀ j, j < n → f j = g j) : pack b n f = pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h 0 (by omega), ih (g := fun j => g (j+1)) (fun j hj => h _ (by omega))]

theorem ext (layout : b*n = 256) (hx : x < 2^256) (hy : y < 2^256)
    (h : ∀ j, j < n → lane b x j = lane b y j) : x = y := by
  exact (ofWord layout hx).symm.trans ((congrPack b h).trans (ofWord layout hy))

theorem pack_add (b n : Nat) (f g : Nat → Nat) :
    pack b n f + pack b n g = pack b n (fun j => f j + g j) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ← ih, Nat.mul_add]; omega

theorem pack_mul (b n : Nat) (f : Nat → Nat) (a : Nat) :
    pack b n f * a = pack b n (fun j => f j * a) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, Nat.add_mul, Nat.mul_assoc, ih]

theorem add (layout : b*n = 256) (h : Bounded n (2^b) (fun j => f j + g j)) :
    wadd (pack b n f) (pack b n g) = pack b n (fun j => f j + g j) := by
  rw [wadd, pack_add, Nat.mod_eq_of_lt (word layout h)]

theorem mul (layout : b*n = 256) (a : Nat) (h : Bounded n (2^b) (fun j => f j * a)) :
    wmul (pack b n f) a = pack b n (fun j => f j * a) := by
  rw [wmul, pack_mul, Nat.mod_eq_of_lt (word layout h)]

theorem subNat (hx : x < 2^256) (h : y ≤ x) : wsub x y = x - y := by
  rw [wsub, Nat.add_sub_assoc h, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem sub (layout : b*n = 256) (hf : Bounded n (2^b) f) (h : ∀ j, j < n → g j ≤ f j) :
    wsub (pack b n f) (pack b n g) = pack b n (fun j => f j - g j) := by
  have e : pack b n (fun j => f j - g j) + pack b n g = pack b n f := by
    rw [pack_add]
    apply ext layout (word layout (fun j hj => by simp [Nat.sub_add_cancel (h j hj), hf j hj]))
      (word layout hf)
    intro j hj
    rw [lane_pack (fun k hk => by simp [Nat.sub_add_cancel (h k hk), hf k hk]) hj,
      lane_pack hf hj, Nat.sub_add_cancel (h j hj)]
  rw [subNat (word layout hf) (by omega)]
  omega

theorem splat (layout : b*n = 256) (hx : x < 2^b) :
    broadcast b n x = pack b n (fun _ => x) := by
  unfold broadcast ones
  rw [mul layout x (fun _ _ => by simpa using hx)]
  simp

theorem upper {s d : Nat} (layout : b*n = 256) (split : s+d = b) (hs : s < 256)
    (hx : x < 2^256) :
    high b n s d x = pack b n (fun j => lane b x j / 2^s) := by
  have hm : 2^d - 1 < 2^b := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : Bounded n (2^b) (fun j => lane b x j / 2^s) :=
    fun j hj => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (digits b n x j hj)
  rw [high, splat layout hm, wand, wshr, ite_eq_left hs]
  apply ext layout (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx))
    (word layout hu)
  intro j hj
  rw [lane_pack hu hj, lane, Nat.and_div_two_pow, Nat.and_mod_two_pow,
    show pack b n (fun _ => 2^d - 1) / 2^(b*j) % 2^b = 2^d-1 from lane_pack (fun _ _ => hm) hj,
    and_low, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega)),
    Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.div_div_eq_div_mul, lane]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, show (j + s < b) = (j < d) by apply propext; constructor <;> intro h <;> omega]

theorem highPack {s d : Nat} (layout : b*n = 256) (split : s+d = b) (hs : s < 256)
    (hf : Bounded n (2^b) f) :
    high b n s d (pack b n f) = pack b n (fun j => f j / 2^s) := by
  rw [upper layout split hs (word layout hf)]
  exact congrPack _ (fun j hj => by rw [lane_pack hf hj])

theorem flagsZero {k : Nat} (layout : (k+1)*n = 256) (hk : k < 256)
    (hf : Bounded n (2^(k+1)) f) :
    high (k+1) n k 1 (pack (k+1) n f) = 0 ↔ Bounded n (2^k) f := by
  rw [highPack layout rfl hk hf]
  constructor
  · intro he j hj
    have h := lane_pack (b := k+1) (f := fun i => f i / 2^k)
      (fun i hi => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (hf i hi)) hj
    simp [he, lane] at h
    exact (Nat.div_eq_zero_iff.mp h.symm).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
  · intro h
    rw [congrPack (g := lane (k+1) 0) _ (fun j hj => by simp [lane, Nat.div_eq_of_lt (h j hj)])]
    exact ofWord layout (Nat.two_pow_pos _)

theorem pow_lt {k : Nat} (hk : k < 256) : 2^k < 2^256 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hk
  rw [Nat.pow_succ] at this
  have := Nat.two_pow_pos k
  omega

theorem range_iff {k : Nat} (layout : (k+1)*n = 256) (hk : k < 256)
    (hp : p ≤ 2^k) (hx : x < 2^256) :
    inRange k n p x = 1 ↔ InRange (k+1) n p x := by
  have flag (a c : Nat) : wand (wiszero a) (wiszero c) = 1 ↔ a = 0 ∧ c = 0 := by
    unfold wiszero
    split <;> split <;> simp_all [wand]
  have hh := flagsZero layout hk (digits (k+1) n x)
  rw [ofWord layout hx] at hh
  unfold inRange
  dsimp only
  rw [flag, hh, subNat (pow_lt hk) hp,
    splat layout (show 2^k - p < 2^(k+1) by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega)]
  have check (h : Bounded n (2^k) (lane (k+1) x)) :
      high (k+1) n k 1 (wadd x (pack (k+1) n (fun _ => 2^k - p))) = 0 ↔ InRange (k+1) n p x := by
    have ha : Bounded n (2^(k+1)) (fun i => lane (k+1) x i + (2^k - p)) := by
      intro i hi
      rw [Nat.pow_succ]
      have := h i hi
      dsimp only; omega
    have e := add layout ha
    rw [ofWord layout hx] at e
    rw [e, flagsZero layout hk ha]
    exact forall_congr' fun i => forall_congr' fun _ => by dsimp only; constructor <;> intro t <;> omega
  constructor
  · exact fun h => (check h.1).mp h.2
  · intro a
    have h : Bounded n (2^k) (lane (k+1) x) := fun i hi => Nat.lt_of_lt_of_le (a i hi) hp
    exact ⟨h, (check h).mpr a⟩
end Proof

theorem broadcast_ok {b n v i : Nat} (layout : b*n = 256) (hv : v < 2^b) (hi : i < n) :
    lane b (broadcast b n v) i = v := by
  rw [Proof.splat layout hv]
  exact Proof.lane_pack (fun _ _ => hv) hi

/-- The nonzero condition used by require!. -/
theorem inRange_ok {k n p x : Nat} (layout : (k+1)*n = 256) (hk : k < 256)
    (hp : p ≤ 2^k) (hx : x < 2^256) :
    inRange k n p x ≠ 0 ↔ InRange (k+1) n p x := by
  rw [← Proof.range_iff layout hk hp hx]
  have flag (a c : Nat) : wand (wiszero a) (wiszero c) ≠ 0 ↔ wand (wiszero a) (wiszero c) = 1 := by
    unfold wiszero
    split <;> split <;> decide
  exact flag _ _

/-- Swap adjacent s-bit blocks, reusing the same mask in both directions. -/
def halfMask (s : Nat) := broadcast (s+s) (256 / (s+s)) (2^s-1)
def swap (s x : Nat) :=
  let mask := halfMask s
  wor (wand (wshr s x) mask) (wshl s (wand x mask))

def bswap16x16 (x : Pack16x16) := swap 8 x
def bswap8x32 (x : Pack8x32) := swap 16 (bswap16x16 x)
def bswap4x64 (x : Pack4x64) := swap 32 (bswap8x32 x)

/-- Bit j in a lane of b bits after byte reversal comes from this index. -/
def reverseByte (b j : Nat) := j / b * b + (b/8 - 1 - j%b/8)*8 + j%8

namespace Proof

theorem leftBit {s j : Nat} (hs : s < 256) (hj : j < 256) (x : Nat) :
    (wshl s x).testBit j = (decide (s ≤ j) && x.testBit (j-s)) := by
  simp only [wshl, ite_eq_left hs, Nat.testBit_mod_two_pow, decide_eq_true hj,
    Bool.true_and, Nat.testBit_mul_two_pow]

theorem laneBit {b j : Nat} (hj : j < b) (x i : Nat) :
    (lane b x i).testBit j = x.testBit (j + b*i) := by
  simp [lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hj]

def route (s j : Nat) := if (halfMask s).testBit j then j+s else j-s

set_option maxHeartbeats 1000000 in
theorem swapBit (s : Nat) (hs : s = 8 ∨ s = 16 ∨ s = 32) (x j : Nat) (hj : j < 256) :
    (swap s x).testBit j = x.testBit (route s j) ∧ route s j < 256 := by
  have table : ∀ i : Fin 256,
      ((decide (s ≤ i.val) && (halfMask s).testBit (i.val-s)) = !(halfMask s).testBit i.val) ∧
      route s i.val < 256 := by
    rcases hs with h|h|h <;> subst s <;> decide +kernel
  have h := table ⟨j,hj⟩
  change (decide (s ≤ j) && (halfMask s).testBit (j-s)) = !(halfMask s).testBit j ∧ _ at h
  refine ⟨?_, h.2⟩
  have lt : s < 256 := by omega
  change (wshr s x &&& halfMask s ||| wshl s (x &&& halfMask s)).testBit j = _
  simp only [Nat.testBit_or, Nat.testBit_and, leftBit lt hj,
    wshr, ite_eq_left lt, Nat.testBit_div_two_pow, route]
  cases e : (halfMask s).testBit j <;> simp [e] at h ⊢
  · simp [h.1.1, h.1.2]
  · by_cases he : s ≤ j
    · simp [he] at h
      simp [h.1]
    · simp [he]

end Proof

open Proof

set_option maxHeartbeats 1500000

theorem bswap16x16_ok (x j : Nat) (hj : j < 256) :
    (bswap16x16 x).testBit j = x.testBit (reverseByte 16 j) := by
  have t : ∀ i : Fin 256, route 8 i.val = reverseByte 16 i.val := by decide +kernel
  exact (swapBit 8 (by decide) x j hj).1.trans (congrArg _ (t ⟨j,hj⟩))

theorem bswap8x32_ok (x j : Nat) (hj : j < 256) :
    (bswap8x32 x).testBit j = x.testBit (reverseByte 32 j) := by
  have t : ∀ i : Fin 256, reverseByte 16 (route 16 i.val) = reverseByte 32 i.val := by decide +kernel
  have h := swapBit 16 (by decide) (bswap16x16 x) j hj
  rw [bswap8x32, h.1, bswap16x16_ok _ _ h.2]
  exact congrArg _ (t ⟨j,hj⟩)

theorem bswap4x64_ok (x j : Nat) (hj : j < 256) :
    (bswap4x64 x).testBit j = x.testBit (reverseByte 64 j) := by
  have t : ∀ i : Fin 256, reverseByte 32 (route 32 i.val) = reverseByte 64 i.val := by decide +kernel
  have h := swapBit 32 (by decide) (bswap8x32 x) j hj
  rw [bswap4x64, h.1, bswap8x32_ok _ _ h.2]
  exact congrArg _ (t ⟨j,hj⟩)

end Adder.Swar
