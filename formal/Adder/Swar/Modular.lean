import Adder.Swar.Core

namespace Adder.Swar

/-- Correct a candidate in [0,2p) by subtracting p from selected lanes. -/
def correct (k n p x : Nat) :=
  let y := wadd x (broadcast (k+1) n (wsub (2^k) p))
  wsub x (wmul (high (k+1) n k 1 y) p)

def addMod (k n p a b : Nat) := correct k n p (wadd a b)
def subMod (k n p a b : Nat) := correct k n p (wsub (wadd a (broadcast (k+1) n p)) b)

/-- Fixed-multiplier Barrett (Shoup). The reciprocal depends only on s and p. -/
def mulScalarMod (k n d p s x : Nat) :=
  let r := wdiv (wmul s (2^d)) p
  let q := high (k+1) n d d (wmul x r)
  correct k n p (wsub (wmul x s) (wmul q p))

namespace Proof
variable {k n p x y s d i : Nat} {f : Nat → Nat}

theorem correct_pack (layout : (k+1)*n = 256) (hk : k < 256)
    (hp : 2*p ≤ 2^k) (hf : Bounded n (2*p) f) :
    correct k n p (pack (k+1) n f) = pack (k+1) n (fun j => f j % p) := by
  have base : 2^(k+1) = 2^k * 2 := Nat.pow_succ ..
  have pos := Nat.two_pow_pos k
  let t j := f j + (2^k - p)
  have ht : Bounded n (2^(k+1)) t := by
    intro j hj
    unfold t
    have := hf j hj
    omega
  have flag (j : Nat) (hj : j < n) :
      t j / 2^k * p ≤ f j ∧ f j - t j / 2^k * p = f j % p := by
    have := hf j hj
    unfold t
    by_cases h : f j < p
    · rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.mod_eq_of_lt h]; exact ⟨Nat.zero_le _, rfl⟩
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.one_mul,
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, rfl⟩
  have hfit : Bounded n (2^(k+1)) f := fun j hj => by have := hf j hj; omega
  have hm : Bounded n (2^(k+1)) (fun j => t j / 2^k * p) :=
    fun j hj => Nat.lt_of_le_of_lt (flag j hj).1 (hfit j hj)
  dsimp only [correct]
  rw [subNat (pow_lt hk) (by omega), splat layout (by omega), add layout ht,
    highPack layout rfl hk ht, mul layout p hm, sub layout hfit (fun j hj => (flag j hj).1)]
  exact congrPack _ (fun j hj => (flag j hj).2)

theorem modular (layout : (k+1)*n = 256) (hk : k < 256)
    (hp : 2*p ≤ 2^k) (hx : x < 2^256) (hy : y < 2^256)
    (a : InRange (k+1) n p x) (b : InRange (k+1) n p y) (hi : i < n) :
    lane (k+1) (addMod k n p x y) i = (lane (k+1) x i + lane (k+1) y i) % p ∧
    lane (k+1) (subMod k n p x y) i = (lane (k+1) x i + p - lane (k+1) y i) % p := by
  have base := Nat.pow_succ 2 k
  have pp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) (a i hi)
  have ha : Bounded n (2*p) (fun j => lane (k+1) x j + lane (k+1) y j) :=
    fun j hj => by rw [Nat.two_mul]; exact Nat.add_lt_add (a j hj) (b j hj)
  have hb : Bounded n (2*p) (fun j => lane (k+1) x j + p - lane (k+1) y j) := by
    intro j hj
    have := a j hj
    dsimp only
    omega
  have lift {u} (hu : Bounded n (2*p) u) : Bounded n (2^(k+1)) u :=
    fun j hj => Nat.lt_of_lt_of_le (hu j hj) (by omega)
  have hc : Bounded n (2^(k+1)) (fun j => lane (k+1) x j + p) := by
    intro j hj
    have := a j hj
    dsimp only
    omega
  have rem (u : Nat → Nat) : Bounded n (2^(k+1)) (fun j => u j % p) :=
    fun _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ pp) (by omega)
  unfold addMod subMod
  rw [← ofWord layout hx, ← ofWord layout hy, splat layout (show p < 2^(k+1) by omega),
    add layout (lift ha), add layout hc, sub layout hc (fun j hj => Nat.le_trans
      (Nat.le_of_lt (b j hj)) (Nat.le_add_left ..)), correct_pack layout hk hp ha,
    correct_pack layout hk hp hb, lane_pack (rem _) hi, lane_pack (rem _) hi,
    ofWord layout hx, ofWord layout hy]
  exact ⟨rfl, rfl⟩

/-- Two floors lose less than two multiples of p since x < B. -/
theorem barrett {B : Nat} (hx : x < B) (hs : s < p) :
    let r := s * B / p
    let q := x * r / B
    r < B ∧ q*p ≤ x*s ∧ x*s - q*p < 2*p ∧ (x*s - q*p) % p = x*s % p := by
  let r := s * B / p
  let q := x * r / B
  have bp : 0 < B := by omega
  have pp : 0 < p := by omega
  have hr : r < B := (Nat.div_lt_iff_lt_mul pp).mpr (by
    rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right hs bp)
  have lower : q*p ≤ x*s := by
    apply Nat.le_of_mul_le_mul_right _ bp
    calc
      q*p*B = q*B*p := by ac_rfl
      _ ≤ x*r*p := Nat.mul_le_mul_right p ((Nat.le_div_iff_mul_le bp).mp (Nat.le_refl q))
      _ = x*(r*p) := Nat.mul_assoc ..
      _ ≤ x*(s*B) := Nat.mul_le_mul_left x ((Nat.le_div_iff_mul_le pp).mp (Nat.le_refl r))
      _ = x*s*B := (Nat.mul_assoc ..).symm
  have upperBound : x*s < q*p + 2*p := by
    suffices h : x*s*B < (q*p + 2*p)*B from Nat.lt_of_not_ge fun hle => Nat.not_le_of_lt h (Nat.mul_le_mul_right B hle)
    have e : x*r < B*q + B := by simpa [Nat.mul_add, q] using Nat.lt_mul_div_succ (x*r) bp
    calc
      x*s*B = x*(s*B) := Nat.mul_assoc ..
      _ ≤ x*(p*(r+1)) := Nat.mul_le_mul_left x (Nat.le_of_lt (Nat.lt_mul_div_succ _ pp))
      _ = (x*r+x)*p := by rw [Nat.mul_comm p, ← Nat.mul_assoc, Nat.mul_succ]
      _ < (B*q+B+B)*p := Nat.mul_lt_mul_of_pos_right (by omega) pp
      _ = (q*p + 2*p)*B := by rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.two_mul, Nat.add_mul]; ac_rfl
  have e := Nat.add_sub_of_le lower
  have em : (x*s-q*p) % p = x*s % p := by
    conv => rhs; rw [← e, Nat.mul_comm q, Nat.mul_add_mod_self_left]
    rw [Nat.mul_comm q]
  exact ⟨hr, lower, by change x*s-q*p < 2*p; omega, em⟩

theorem product (layout : (k+1)*n = 256) (split : d+d = k+1) (hk : k < 256)
    (small : p ≤ 2^d) (hp : 2*p ≤ 2^k) (hs : s < p)
    (hx : x < 2^256) (a : InRange (k+1) n p x) (hi : i < n) :
    lane (k+1) (wmul x s) i = lane (k+1) x i * s ∧
    lane (k+1) (mulScalarMod k n d p s x) i = lane (k+1) x i * s % p := by
  let u := lane (k+1) x
  let r := s * 2^d / p
  let q j := u j * r / 2^d
  have hd : d < 256 := by omega
  have sq : 2^d * 2^d = 2^(k+1) := by rw [← Nat.pow_add, split]
  have hs' := Nat.lt_of_lt_of_le hs small
  have h (j) (hj : j < n) := barrett (Nat.lt_of_lt_of_le (a j hj) small) hs
  have fits (v) (hv : v < 2^d) : Bounded n (2^(k+1)) (fun j => u j * v) := by
    intro j hj
    rw [← sq]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_trans (Nat.le_of_lt (a j hj)) small) hv (Nat.two_pow_pos _)
  have hf := fits s hs'
  have hr := fits r (h i hi).1
  have hq : ∀ j, j < n → q j * p ≤ u j * s := fun j hj => (h j hj).2.1
  have hqp : Bounded n (2^(k+1)) (fun j => q j * p) :=
    fun j hj => Nat.lt_of_le_of_lt (hq j hj) (hf j hj)
  have hrem : Bounded n (2*p) (fun j => u j * s - q j*p) := fun j hj => (h j hj).2.2.1
  have hsB : s * 2^d < 2^256 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs' (Nat.two_pow_pos _))
    (by rw [sq]; exact Nat.pow_le_pow_right (by decide) hk)
  have pp : 0 < p := by omega
  have ex : pack (k+1) n u = x := ofWord layout hx
  have mx := mul layout s hf
  have mr := mul layout r hr
  rw [ex] at mx mr
  constructor
  · rw [mx, lane_pack hf hi]
  · have er : wdiv (wmul s (2^d)) p = r := by
      rw [wmul, Nat.mod_eq_of_lt hsB, wdiv, ite_eq_right (Nat.ne_of_gt pp)]
    dsimp only [mulScalarMod]
    rw [er, mr, mx, highPack layout split hd hr, mul layout p hqp, sub layout hf hq,
      correct_pack layout hk hp hrem, lane_pack (fun _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ pp)
        (by rw [Nat.pow_succ]; omega)) hi]
    exact (h i hi).2.2.2

end Proof
end Adder.Swar
