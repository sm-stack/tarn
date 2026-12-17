/-
Local word identities in a proposed intermediate graph. A mask is an
upper bound on possible one bits. Unknowns can be arbitrary naturals,
even in a loop body. Only the counter of a bounded loop gets a bound
from the caller. This file knows nothing about the emitted code.
-/
import Adder.Proof.RefineArr

namespace Adder.Kernel.Simplify

/-- Look through a node only if its inputs precede it. -/
def get (c : Ctx) (i : Nat) : Option Node :=
  match c.node i with
  | some n => if n.readsB i then some n else none
  | none => none

theorem lookup {c : Ctx} {i : Nat} {n : Node} (h : get c i = some n) :
    c.node i = some n ∧ n.readsB i = true := by
  unfold get at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, by assumption⟩
    · cases h
  · cases h

/-- The interface to graph evaluation used by the arithmetic checker. -/
structure Values (c : Ctx) (r : Option Nat) (v : Nat → Nat) : Prop where
  num : ∀ {i k}, c.node i = some (.num k) → v i = k
  op : ∀ {i o xs}, get c i = some (.op o xs) → v i = o.eval (xs.map v)
  branch : ∀ {i t x y}, get c i = some (.ite t x y) → v i = if v t = 0 then v y else v x
  word : ∀ {i}, isWordNode c i = true → v i < W
  hash : ∀ {i xs cuts}, get c i = some (.hash xs cuts) → v i < W
  keccak : ∀ {i xs}, get c i = some (.keccak xs) → v i < W
  counter : ∀ {i j}, c.node i = some (.wvar j) → r = some j → v i < W

def lit (c : Ctx) (i : Nat) : Option Nat :=
  match c.node i with
  | some (.num n) => some n
  | _ => none

variable {c : Ctx} {r : Option Nat} {v : Nat → Nat}
theorem Values.litEq (h : Values c r v) {i n} (e : lit c i = some n) : v i = n := by
  unfold lit at e
  split at e
  · cases e; exact h.num (by assumption)
  · cases e

def mask (n : Nat) := 2 ^ n - 1

-- The library proof of this identity depends on Classical.choice.
theorem bit_mask (n i : Nat) : Nat.testBit (2^n-1) i = decide (i < n) := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_one, Nat.pow_succ]
      have := Nat.two_pow_pos n
      rw [decide_eq_true (show 0 < n+1 by omega), decide_eq_true_eq]
      omega
  | succ i ih =>
    cases n with
    | zero => simp only [Nat.pow_zero, Nat.sub_self, Nat.zero_testBit, Nat.not_lt_zero, decide_false]
    | succ n =>
      rw [Nat.testBit_succ, Nat.pow_succ, show (2^n * 2 - 1) / 2 = 2^n - 1 by omega, ih]
      simp only [Nat.succ_lt_succ_iff]

/-- An overestimate, or no finite bound. A shift left cuts at bit 256
    even for an input without a bound. -/
def bits (c : Ctx) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, x =>
    match get c x with
    | some (.num k) => some k
    | some (.op .and [a,b]) =>
      match bits c f a, bits c f b with
      | some m, some n => some (m &&& n)
      | some m, none | none, some m => some m
      | none, none => lit c b <|> lit c a
    | some (.op .or [a,b]) | some (.op .xor [a,b]) | some (.ite _ a b) =>
      match bits c f a, bits c f b with
      | some m, some n => some (m ||| n)
      | _, _ => none
    | some (.op .shl [s,a]) =>
      match lit c s with
      | some k => if k < 256 then some (((bits c f a).getD (mask 256) <<< k) &&& mask 256) else none
      | none => none
    | some (.op .shr [s,a]) =>
      match lit c s, bits c f a with
      | some k, some n => if k < 256 then some (n >>> k) else none
      | _, _ => none
    | some (.op .mod [_,m]) | some (.op .addmod [_,_,m]) | some (.op .mulmod [_,_,m]) =>
      (lit c m).map fun n => mask ((n-1).log2 + 1)
    | some (.keccak ..) | some (.hash ..) => some (mask 256)
    | _ => if isWordNode c x then some (mask 256) else none

def Covers (x m : Nat) := ∀ i, x.testBit i = true → m.testBit i = true

theorem low {x n : Nat} (h : x < 2 ^ n) : Covers x (mask n) := by
  intro i hi
  rw [mask, bit_mask, decide_eq_true_eq]
  exact Nat.lt_of_not_ge fun e => Bool.noConfusion (hi.symm.trans
    (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) e))))

theorem residue {m x n : Nat} (e : (lit c m).map (fun k => mask ((k-1).log2 + 1)) = some n)
    (h : Values c r v) : Covers (if v m = 0 then 0 else x % v m) n := by
  obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp e
  rw [h.litEq hk]
  apply low
  have := Nat.lt_log2_self (n := k-1)
  split
  · omega
  · have := Nat.mod_lt x (y := k) (by omega); omega

theorem bits_ok (h : Values c r v) : ∀ f x n, bits c f x = some n → Covers (v x) n
  | 0, _, _, e => by cases e
  | f+1, x, n, e => by
    simp only [bits] at e
    split at e
    · rename_i k hk
      cases e; rw [h.num (lookup hk).1]; exact fun _ a => a
    · rename_i a b hx
      rw [h.op hx]; change Covers (v a &&& v b) n
      intro i hi
      rw [Nat.testBit_and, Bool.and_eq_true] at hi
      split at e
      · rename_i m l hm hl
        cases e; rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨bits_ok h f a m hm i hi.1, bits_ok h f b l hl i hi.2⟩
      · cases e; exact bits_ok h f a _ (by assumption) i hi.1
      · cases e; exact bits_ok h f b _ (by assumption) i hi.2
      · cases hb : lit c b with
        | some l => simp [hb] at e; subst n; rw [← h.litEq hb]; exact hi.2
        | none => simp [hb] at e; rw [← h.litEq e]; exact hi.1
    · rename_i a b hx
      rw [h.op hx]; change Covers (v a ||| v b) n
      split at e
      · rename_i m l hm hl
        cases e
        intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true] at *
        exact hi.imp (bits_ok h f a m hm i) (bits_ok h f b l hl i)
      · cases e
    · rename_i a b hx
      rw [h.op hx]; change Covers (v a ^^^ v b) n
      split at e
      · rename_i m l hm hl
        cases e
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true]
        rw [Nat.testBit_xor] at hi
        apply Or.imp (bits_ok h f a m hm i) (bits_ok h f b l hl i)
        revert hi; cases (v a).testBit i <;> cases (v b).testBit i <;> decide
      · cases e
    · rename_i t a b hx
      rw [h.branch hx]
      split at e
      · rename_i m l hm hl
        cases e
        intro i hi
        rw [Nat.testBit_or, Bool.or_eq_true]
        split at hi
        · exact .inr (bits_ok h f b l hl i hi)
        · exact .inl (bits_ok h f a m hm i hi)
      · cases e
    · rename_i s a hx
      split at e
      · rename_i k hk
        split at e
        · rename_i lt
          cases e
          rw [h.op hx]; simp only [List.map, Op.eval, h.litEq hk, ite_eq_left lt, ← Nat.shiftLeft_eq, W]
          intro i hi
          simp only [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftLeft, mask,
            bit_mask, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
          refine ⟨⟨hi.2.1, ?_⟩, hi.1⟩
          cases hm : bits c f a with
          | some m => exact bits_ok h f a m hm _ hi.2.2
          | none => simp only [Option.getD, bit_mask, decide_eq_true_eq]; omega
        · cases e
      · cases e
    · rename_i s a hx
      split at e
      · rename_i k m hk hm
        split at e
        · rename_i lt
          cases e
          rw [h.op hx]; simp only [List.map, Op.eval, h.litEq hk, ite_eq_left lt, ← Nat.shiftRight_eq_div_pow]
          intro i hi
          rw [Nat.testBit_shiftRight] at hi ⊢
          exact bits_ok h f a m hm _ hi
        · cases e
      · cases e
    · rename_i _ _ hx; rw [h.op hx]; exact residue (x := _) e h
    · rename_i _ _ _ hx; rw [h.op hx]; exact residue (x := _ + _) e h
    · rename_i _ _ _ hx; rw [h.op hx]; exact residue (x := _ * _) e h
    · cases e; exact low (h.keccak (by assumption))
    · cases e; exact low (h.hash (by assumption))
    · split at e
      · cases e; exact low (h.word (by assumption))
      · cases e


def clip (x d m : Nat) := (x >>> d) &&& m

theorem clip_or (x y d m : Nat) :
    clip (x ||| y) d m = clip x d m ||| clip y d m := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [clip, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  cases m.testBit i <;> simp

theorem clip_left (x d m k : Nat) (hk : k ≤ d) :
    clip ((x <<< k) % W) d m = clip x (d-k) (m &&& (mask 256 >>> d)) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [clip, W, mask, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, bit_mask, show d+i-k = d-k+i by omega,
    decide_eq_true (show d+i ≥ k by omega), Bool.true_and]
  simp [Bool.and_comm, Bool.and_left_comm]

theorem clip_right (x d m k : Nat) :
    clip (x >>> k) d m = clip x (k+d) m := by
  simp only [clip, Nat.shiftRight_add]

theorem clip_and (x d m k : Nat) :
    clip (x &&& k) d m = clip x d (clip k d m) := by
  apply Nat.eq_of_testBit_eq; intro i
  simp [clip, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_assoc]

def clear (c : Ctx) (x d m : Nat) : Bool :=
  match bits c 8 x with
  | some b => clip b d m == 0
  | none => false

theorem clear_ok (h : Values c r v) {x d m} (e : clear c x d m = true) : clip (v x) d m = 0 := by
  unfold clear at e
  split at e
  · rename_i b hb
    apply Nat.eq_of_testBit_eq; intro i
    have z := congrArg (fun y : Nat => y.testBit i) (eq_of_beq e)
    simp only [clip, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at z ⊢
    by_cases t : (v x).testBit (d+i) = true
    · rw [t, ← bits_ok h 8 x b hb _ t]; exact z
    · simp [t]
  · cases e

def fits (c : Ctx) (x d m : Nat) : Bool :=
  match bits c 8 x with
  | some b => clip b d m == b >>> d
  | none => false

theorem fits_ok (h : Values c r v) {x d m} (e : fits c x d m = true) : clip (v x) d m = v x >>> d := by
  unfold fits at e
  split at e
  · rename_i b hb
    apply Nat.eq_of_testBit_eq; intro i
    have z := congrArg (fun y : Nat => y.testBit i) (eq_of_beq e)
    simp only [clip, Nat.testBit_and, Nat.testBit_shiftRight] at z ⊢
    by_cases t : (v x).testBit (d+i) = true
    · rw [t, ← bits_ok h 8 x b hb _ t]; exact z
    · simp [t]
  · cases e

def shifted (c : Ctx) (x d w : Nat) : Bool :=
  (d == 0 && w == x) ||
  match get c w with
  | some (.op .shr [s,a]) => lit c s == some d && decide (d < 256) && a == x
  | _ => false

theorem shifted_ok (h : Values c r v) {x d w} (e : shifted c x d w = true) : v w = v x >>> d := by
  simp only [shifted, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  rcases e with ⟨rfl,rfl⟩ | e
  · simp
  split at e
  · rename_i s a hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
    simp only [h.op hw, List.map, Op.eval, h.litEq e.1.1, e.2, ite_eq_left e.1.2, Nat.shiftRight_eq_div_pow]
  · cases e

def leaf (c : Ctx) (x d m w : Nat) : Bool :=
  (shifted c x d w && fits c x d m) ||
  match get c w with
  | some (.op .and [a,b]) => shifted c x d a && lit c b == some m
  | _ => false

theorem leaf_ok (h : Values c r v) {x d m w} (e : leaf c x d m w = true) : v w = clip (v x) d m := by
  simp only [leaf, Bool.or_eq_true, Bool.and_eq_true] at e
  rcases e with ⟨hs,hf⟩ | e
  · exact (shifted_ok h hs).trans (fits_ok h hf).symm
  split at e
  · rename_i a b hw
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [h.op hw]; simp only [List.map, shifted_ok h e.1, h.litEq e.2]; rfl
  · cases e

/-- Follow one contributing branch at a time, carrying the requested
    bits back through each shift. Every discarded branch must be clear. -/
def slice (c : Ctx) (w : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | f+1, x, d, m => leaf c x d m w ||
    match get c x with
    | some (.op .or [a,b]) =>
      (clear c a d m && slice c w f b d m) || (clear c b d m && slice c w f a d m)
    | some (.op .shl [s,a]) =>
      match lit c s with
      | some k => decide (k ≤ d ∧ k < 256) && slice c w f a (d-k) (m &&& (mask 256 >>> d))
      | none => false
    | some (.op .shr [s,a]) =>
      match lit c s with
      | some k => decide (k < 256) && slice c w f a (k+d) m
      | none => false
    | some (.op .and [a,b]) =>
      match lit c b, lit c a with
      | some k, _ => slice c w f a d (clip k d m)
      | _, some k => slice c w f b d (clip k d m)
      | _, _ => false
    | _ => false

theorem slice_ok (h : Values c r v) (w : Nat) : ∀ f x d m, slice c w f x d m = true → v w = clip (v x) d m
  | 0, _, _, _, e => by cases e
  | f+1, x, d, m, e => by
    simp only [slice, Bool.or_eq_true] at e
    rcases e with e | e
    · exact leaf_ok h e
    split at e
    · rename_i a b hx
      rw [h.op hx]; change v w = clip (v a ||| v b) d m
      rw [clip_or]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at e
      rcases e with ⟨z,t⟩ | ⟨z,t⟩
      · rw [clear_ok h z, Nat.zero_or]; exact slice_ok h w f _ _ _ t
      · rw [clear_ok h z, Nat.or_zero]; exact slice_ok h w f _ _ _ t
    · rename_i s a hx
      split at e
      · rename_i k hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        simp only [h.op hx, List.map, Op.eval, h.litEq hk, ite_eq_left e.1.2, ← Nat.shiftLeft_eq, clip_left _ _ _ _ e.1.1]
        exact slice_ok h w f _ _ _ e.2
      · cases e
    · rename_i s a hx
      split at e
      · rename_i k hk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at e
        simp only [h.op hx, List.map, Op.eval, h.litEq hk, ite_eq_left e.1, ← Nat.shiftRight_eq_div_pow, clip_right]
        exact slice_ok h w f _ _ _ e.2
      · cases e
    · rename_i a b hx
      rw [h.op hx]; change v w = clip (v a &&& v b) d m
      split at e
      · rename_i k hk
        rw [h.litEq hk, clip_and]; exact slice_ok h w f _ _ _ e
      · rename_i k hk _
        rw [Nat.and_comm, h.litEq hk, clip_and]; exact slice_ok h w f _ _ _ e
      · cases e
    · cases e

/-- A factor which guards subtraction at zero. The extra modulus at
    zero disappears in the enclosing exact modular operation. -/
def guarded (c : Ctx) (m p q : Nat) : Bool :=
  match get c p, get c q with
  | some (.op .iszero [z]), some (.op .sub [n,a]) =>
    n == m && isWordNode c m && decide (get c z = some (.op .iszero [a]))
  | _, _ => false

def raw (c : Ctx) (m x : Nat) : Nat :=
  match get c x with
  | some (.op .mod [a,n]) => if n = m then a else x
  | some (.op .mul [p,q]) =>
    if guarded c m p q then q else if guarded c m q p then p else x
  | _ => x

theorem guarded_ok (h : Values c r v) {p q m} (e : guarded c m p q = true) :
    ((v p * v q) % W) % v m = v q % v m := by
  unfold guarded at e
  split at e
  · rename_i z n a hp hq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
    rw [h.op hp, h.op hq]
    have hm := h.word e.1.2
    simp only [List.map, Op.eval, h.op e.2, e.1.1]
    by_cases ha : v a = 0
    · simp [ha, Nat.mod_eq_of_lt hm]
    · simp [ha]
  · cases e

theorem raw_ok (h : Values c r v) (m x : Nat) (hm : v m ≠ 0) :
    v (raw c m x) % v m = v x % v m := by
  unfold raw
  split
  · rename_i a n hx
    split
    · subst n; simp [h.op hx, Op.eval, hm]
    · rfl
  · rename_i p q hx
    split
    · rename_i e
      rw [h.op hx]; exact (guarded_ok h e).symm
    · split
      · rename_i e
        rw [h.op hx]; simp only [List.map, Op.eval, Nat.mul_comm (v p)]
        exact (guarded_ok h e).symm
      · rfl
  · rfl

def reduced (c : Ctx) (x m : Nat) : Bool :=
  match get c x with
  | some (.op .mod [_,n]) | some (.op .addmod [_,_,n]) | some (.op .mulmod [_,_,n]) => m == n
  | _ => false

theorem reduced_ok (h : Values c r v) {x m} (e : reduced c x m = true) :
    Op.mod.eval [v x, v m] = v x := by
  unfold reduced at e
  split at e <;> try cases e
  all_goals
    rename_i hx
    simp only [beq_iff_eq] at e
    subst m
    rw [h.op hx]
    simp only [List.map, Op.eval]
    split <;> simp

def isOp (c : Ctx) (w : Nat) (o : Op) (xs : List Nat) := decide (get c w = some (.op o xs))

theorem Values.eqOp (h : Values c r v) {w o xs} (e : isOp c w o xs = true) :
    v w = o.eval (xs.map v) := h.op (of_decide_eq_true e)

/-- Inclusive numeric bounds for delayed reduction. A parameter can denote
    an arbitrary natural. Only explicit operations and word facts bound it.
    Refuse a wrapped upper endpoint, even if its residue would be small. -/
def upper (c : Ctx) : Nat → Nat → Option Nat
  | 0, _ => none
  | f+1, i =>
    match get c i with
    | some (.op .add [a,b]) => do
      let n := (← upper c f a) + (← upper c f b)
      if n < W then some n else none
    | some (.op .mul [a,b]) => do
      let n := (← upper c f a) * (← upper c f b)
      if n < W then some n else none
    | some (.op .shr [s,a]) => do
      let k ← lit c s
      if k < 256 then some ((← upper c f a) / 2^k) else none
    | some (.op .mod [_,m]) | some (.op .addmod [_,_,m]) | some (.op .mulmod [_,_,m]) =>
      (lit c m).map (· - 1)
    | _ => bits c 2 i

private theorem residue_le (x m : Nat) : (if m = 0 then 0 else x % m) ≤ m-1 := by
  split
  · exact Nat.zero_le _
  · have := Nat.mod_lt x (y := m) (by omega); omega

theorem upper_ok (h : Values c r v) : ∀ f i n, upper c f i = some n → v i ≤ n
  | 0, _, _, e => by cases e
  | f+1, i, n, e => by
    simp only [upper] at e
    split at e
    · rename_i a b hi
      obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨y,hy,he⟩ := Option.bind_eq_some_iff.mp he
      split at he <;> cases he
      rw [h.op hi]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add (upper_ok h f a x hx) (upper_ok h f b y hy))
    · rename_i a b hi
      obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨y,hy,he⟩ := Option.bind_eq_some_iff.mp he
      split at he <;> cases he
      rw [h.op hi]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul (upper_ok h f a x hx) (upper_ok h f b y hy))
    · rename_i s a hi
      obtain ⟨k,hk,he⟩ := Option.bind_eq_some_iff.mp e
      split at he
      · obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp he
        cases he
        rw [h.op hi]
        simp only [List.map, Op.eval, h.litEq hk, ite_eq_left (by assumption : k < 256)]
        exact Nat.div_le_div_right (upper_ok h f a x hx)
      · cases he
    · rename_i a m hi
      obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [h.op hi, ← h.litEq hk]; exact residue_le (v a) _
    · rename_i a b m hi
      obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [h.op hi, ← h.litEq hk]; exact residue_le (v a + v b) _
    · rename_i a b m hi
      obtain ⟨k,hk,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [h.op hi, ← h.litEq hk]; exact residue_le (v a * v b) _
    · exact Nat.le_of_testBit (bits_ok h 2 i n e)

/-- A sum or product of bounded words may be narrower than the word
    mask. Test all bits up through the inclusive numeric endpoint. -/
def narrow (c : Ctx) (w x m : Nat) : Bool :=
  w == x && match upper c 12 x with
    | some n => (mask (n.log2 + 1) &&& m) == mask (n.log2 + 1)
    | none => false

theorem narrow_ok (h : Values c r v) {w x m} (e : narrow c w x m = true) :
    v w = v x &&& m := by
  simp only [narrow, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨rfl,e⟩ := e
  split at e
  · rename_i n hn
    have bound := low (Nat.lt_of_le_of_lt (upper_ok h 12 _ n hn) Nat.lt_log2_self)
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : (v _).testBit i with
    | false => rfl
    | true =>
      have t := congrArg (fun a : Nat => a.testBit i) (eq_of_beq e)
      simp only [Nat.testBit_and, bound i hi, Bool.true_and] at t
      exact t.symm
  · cases e

def belowMod (c : Ctx) (x m : Nat) : Bool :=
  match upper c 12 x, lit c m with
  | some a, some n => decide (a < n)
  | _, _ => false

theorem belowMod_ok (h : Values c r v) {x m} (e : belowMod c x m = true) :
    Op.mod.eval [v x, v m] = v x := by
  unfold belowMod at e
  split at e
  · rename_i a n ha hn
    have lt := Nat.lt_of_le_of_lt (upper_ok h 12 x a ha) (of_decide_eq_true e)
    simp [Op.eval, h.litEq hn, Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) lt), Nat.mod_eq_of_lt lt]
  · cases e

/-- At a reducing use, either keep the old argument, use the ordinary
    simplifier, or prove its unreduced operation cannot overflow. -/
def congruent (c : Ctx) (m x a : Nat) : Bool :=
  a == x || a == raw c m x ||
    match get c x with
    | some (.op .addmod [i,j,n]) => n == m && isOp c a .add [i,j] &&
        match upper c 12 i, upper c 12 j with
        | some l, some r => decide (l+r < W)
        | _, _ => false
    | some (.op .mulmod [i,j,n]) => n == m && isOp c a .mul [i,j] &&
        match upper c 12 i, upper c 12 j with
        | some l, some r => decide (l*r < W)
        | _, _ => false
    | _ => false

theorem congruent_ok (h : Values c r v) {m x a} (hm : v m ≠ 0)
    (e : congruent c m x a = true) : v a % v m = v x % v m := by
  simp only [congruent, Bool.or_eq_true, beq_iff_eq] at e
  rcases e with (rfl | rfl) | e
  · rfl
  · exact raw_ok h m x hm
  split at e
  · rename_i i j n hx
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,ha⟩,e⟩ := e
    split at e
    · rename_i l u hl hu
      have lt := Nat.lt_of_le_of_lt (Nat.add_le_add (upper_ok h 12 i l hl) (upper_ok h 12 j u hu)) (of_decide_eq_true e)
      simp [h.eqOp ha, h.op hx, Op.eval, hm, Nat.mod_eq_of_lt lt]
    · cases e
  · rename_i i j n hx
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨rfl,ha⟩,e⟩ := e
    split at e
    · rename_i l u hl hu
      have lt := Nat.lt_of_le_of_lt (Nat.mul_le_mul (upper_ok h 12 i l hl) (upper_ok h 12 j u hu)) (of_decide_eq_true e)
      simp [h.eqOp ha, h.op hx, Op.eval, hm, Nat.mod_eq_of_lt lt]
    · cases e
  · cases e

def delayed (c : Ctx) (w : Nat) (o : Op) (x y m : Nat) : Bool :=
  match get c w with
  | some (.op op [a,b,n]) => decide (op = o) && n == m && congruent c m x a && congruent c m y b
  | _ => false

theorem delayed_ok (h : Values c r v) {w o x y m} (ho : o = .addmod ∨ o = .mulmod)
    (e : delayed c w o x y m = true) : v w = o.eval [v x, v y, v m] := by
  unfold delayed at e
  split at e
  · rename_i op a b n hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
    obtain ⟨⟨⟨rfl,rfl⟩,ha⟩,hb⟩ := e
    rw [h.op hw]
    by_cases hm : v n = 0
    · rcases ho with rfl | rfl <;> simp [Op.eval, hm]
    rcases ho with rfl | rfl
    · simp only [List.map, Op.eval, ite_eq_right hm]
      rw [Nat.add_mod, congruent_ok h hm ha, congruent_ok h hm hb, ← Nat.add_mod]
    · simp only [List.map, Op.eval, ite_eq_right hm]
      rw [Nat.mul_mod, congruent_ok h hm ha, congruent_ok h hm hb, ← Nat.mul_mod]
  · cases e

def modular (c : Ctx) (w : Nat) (o : Op) (x y m : Nat) : Bool :=
  let a := raw c m x
  let b := raw c m y
  isOp c w o [a,b,m] ||
    (decide (o = .mulmod) &&
     ((lit c a == some 1 && isOp c w .mod [b,m]) || (lit c b == some 1 && isOp c w .mod [a,m])))

theorem modular_ok (h : Values c r v) {w o x y m} (ho : o = .addmod ∨ o = .mulmod)
    (e : modular c w o x y m = true) : v w = o.eval [v x, v y, v m] := by
  have eq : v w = o.eval [v (raw c m x), v (raw c m y), v m] := by
    simp only [modular, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
    rcases e with e | ⟨rfl, ⟨a,b⟩ | ⟨a,b⟩⟩
    · exact h.eqOp e
    · simp [h.eqOp b, h.litEq a, Op.eval]
    · simp [h.eqOp b, h.litEq a, Op.eval]
  rw [eq]
  by_cases hm : v m = 0
  · rcases ho with rfl | rfl <;> simp [Op.eval, hm]
  rcases ho with rfl | rfl
  · simp only [Op.eval, ite_eq_right hm]
    rw [Nat.add_mod, raw_ok h m x hm, raw_ok h m y hm, ← Nat.add_mod]
  · simp only [Op.eval, ite_eq_right hm]
    rw [Nat.mul_mod, raw_ok h m x hm, raw_ok h m y hm, ← Nat.mul_mod]

private def bounded (c : Ctx) (x : Nat) : Bool :=
  match upper c 12 x with
  | some n => decide (n < W)
  | none => false

private theorem bounded_ok (h : Values c r v) {x} (e : bounded c x = true) : v x < W := by
  unfold bounded at e
  split at e
  · exact Nat.lt_of_le_of_lt (upper_ok h _ _ _ (by assumption)) (of_decide_eq_true e)
  · cases e

-- Local parameters may denote arbitrary naturals. AND needs only one
-- bounded operand, whereas OR and XOR need both.
def wraps (c : Ctx) (x : Nat) : Bool :=
  match get c x with
  | some (.op .add [_,_]) | some (.op .sub [_,_]) | some (.op .mul [_,_]) | some (.op .shl [_,_])
  | some (.op .lt [_,_]) | some (.op .eq [_,_]) | some (.op .iszero [_]) | some (.op .byte [_,_]) => true
  | some (.op .and [a,b]) => bounded c b || bounded c a
  | some (.op .or [a,b]) | some (.op .xor [a,b]) => bounded c a && bounded c b
  | some (.op .mod [_,m]) | some (.op .addmod [_,_,m]) | some (.op .mulmod [_,_,m]) => bounded c m
  | some (.op .div [a,_]) | some (.op .shr [_,a]) => bounded c a
  | _ => false

private theorem wraps_ok (h : Values c r v) {x} (e : wraps c x = true) : v x < W := by
  unfold wraps at e
  split at e <;> try contradiction
  all_goals rw [h.op (by assumption)]; simp only [List.map, Op.eval]
  all_goals try exact Nat.mod_lt _ (by decide : 0 < W)
  all_goals try (split <;> first
    | decide
    | exact Nat.mod_lt _ (by decide : 0 < W)
    | exact Nat.lt_trans (Nat.mod_lt _ (by omega : 0 < 256)) (by decide : 256 < W)
    | exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (bounded_ok h e)
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (bounded_ok h e))
  · rcases Bool.or_eq_true_iff.mp e with e | e
    · exact Nat.lt_of_le_of_lt Nat.and_le_right (bounded_ok h e)
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (bounded_ok h e)
  · exact Nat.or_lt_two_pow (bounded_ok h (Bool.and_eq_true_iff.mp e).1) (bounded_ok h (Bool.and_eq_true_iff.mp e).2)
  · exact Nat.xor_lt_two_pow (bounded_ok h (Bool.and_eq_true_iff.mp e).1) (bounded_ok h (Bool.and_eq_true_iff.mp e).2)

-- Packing a checked quotient need not reduce it a second time.
private def quotient (c : Ctx) (x : Nat) : Bool :=
  match get c x with
  | some (.op .div [a,_]) => wraps c a
  | _ => false

def small (c : Ctx) (r : Option Nat) (x : Nat) : Bool :=
  isWordNode c x || wraps c x || quotient c x || match c.node x with
  | some (.wvar j) => r == some j
  | _ => false

theorem small_ok (h : Values c r v) {x} (e : small c r x = true) : v x < W := by
  simp only [small, Bool.or_eq_true] at e
  rcases e with ((e | e) | e) | e
  · exact h.word e
  · exact wraps_ok h e
  · unfold quotient at e
    split at e <;> try contradiction
    rw [h.op (by assumption)]
    simp only [List.map, Op.eval]
    split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (wraps_ok h e)
  split at e
  · exact h.counter (by assumption) (eq_of_beq e)
  · cases e

def cancel (c : Ctx) (r : Option Nat) (w a b : Nat) : Bool :=
  match get c a, get c b with
  | some (.op .sub [n,k]), some (.op .sub [p,j]) =>
    n == p && small c r k && small c r j && isOp c w .sub [j,k]
  | _, _ => false

theorem sub_cancel (n j k : Nat) (hj : j < W) (hk : k < W) :
    ((n + W - k) % W + W - (n + W - j) % W) % W = (j + W - k) % W := by
  have hW : 0 < W := by decide
  have hm := Nat.mod_lt (n + W - j) hW
  have a := Nat.mod_add_div (n + W - j) W
  have b := Nat.mod_add_div (n + W - k) W
  have t : ((n + W - k) % W + W - (n + W - j) % W) + W * ((n + W - k) / W) =
      (j + W - k) + W * ((n + W - j) / W) := by omega
  simpa only [Nat.add_mul_mod_self_left] using congrArg (· % W) t

theorem cancel_ok (h : Values c r v) {w a b} (e : cancel c r w a b = true) :
    v w = Op.sub.eval [v a,v b] := by
  unfold cancel at e
  split at e
  · rename_i n k p j ha hb
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    simp only [h.eqOp e.2, h.op ha, h.op hb, e.1.1.1, List.map, Op.eval]
    exact (sub_cancel _ _ _ (small_ok h e.1.2) (small_ok h e.1.1.2)).symm
  · cases e

def twice (c : Ctx) (w x : Nat) :=
  match get c w with
  | some (.op .shl [s,y]) => lit c s == some 1 && x == y
  | _ => false

theorem twice_ok (h : Values c r v) {w x} (e : twice c w x = true) : v w = v x * 2 % W := by
  unfold twice at e
  split at e
  · rename_i s y hw
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    simp [h.op hw, h.litEq e.1, e.2, Op.eval]
  · cases e

def fuseAdd (c : Ctx) (w a m : Nat) : Bool :=
  match get c a with
  | some (.op .add [x,y]) => isOp c w .addmod [x,y,m] &&
    match upper c 12 x, upper c 12 y with
    | some i, some j => decide (i + j < W)
    | _, _ => false
  | _ => false

theorem fuseAdd_ok (h : Values c r v) {w a m} (e : fuseAdd c w a m = true) :
    v w = Op.mod.eval [v a, v m] := by
  unfold fuseAdd at e
  split at e
  · rename_i x y ha
    obtain ⟨hw,e⟩ := Bool.and_eq_true_iff.mp e
    split at e
    · rename_i i j hi hj
      have lt := Nat.lt_of_le_of_lt (Nat.add_le_add (upper_ok h 12 x i hi) (upper_ok h 12 y j hj)) (of_decide_eq_true e)
      simp only [h.eqOp hw, h.op ha, List.map, Op.eval, Nat.mod_eq_of_lt lt]
    · cases e
  · cases e

private def atomFlag (c : Ctx) (w : Nat) : Bool :=
  match get c w with
  | some (.op .iszero [_]) | some (.op .eq [_,_]) | some (.op .lt [_,_]) => true
  | _ => false

private theorem atomFlag_ok (h : Values c r v) {w} (e : atomFlag c w = true) : v w = 0 ∨ v w = 1 := by
  unfold atomFlag at e
  split at e
  all_goals first | contradiction | (rename_i hw; simp only [h.op hw, List.map, Op.eval]; split <;> decide)

def flag (c : Ctx) (w : Nat) : Bool :=
  atomFlag c w || match get c w with
  | some (.op .or [a,b]) => atomFlag c a && atomFlag c b
  | _ => false

theorem flag_ok (h : Values c r v) {w} (e : flag c w = true) : v w = 0 ∨ v w = 1 := by
  rcases Bool.or_eq_true_iff.mp e with e | e
  · exact atomFlag_ok h e
  split at e <;> try contradiction
  rename_i hw
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp e
  rcases atomFlag_ok h ha with a | a <;> rcases atomFlag_ok h hb with b | b <;>
    simp only [h.op hw, List.map, Op.eval, a, b] <;> decide

-- A local proof keeps the arithmetic certificate constructive.
private theorem complementBit {x n : Nat} (hx : x < 2^n) (i : Nat) :
    (mask n - x).testBit i = (decide (i < n) && !x.testBit i) := by
  induction i generalizing x n with
  | zero =>
    cases n with
    | zero => simp only [mask, Nat.pow_zero, Nat.sub_self, Nat.zero_sub, Nat.zero_testBit, Nat.not_lt_zero, decide_false, Bool.false_and]
    | succ n =>
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      simp only [mask, Nat.pow_succ, Nat.pow_zero, Nat.div_one, Nat.zero_lt_succ,
        decide_true, Bool.true_and]
      rw [Nat.pow_succ] at hx
      by_cases h : x % 2 = 1
      · rw [decide_eq_true h, decide_eq_false (by omega : (2^n * 2 - 1 - x) % 2 ≠ 1)]
        rfl
      · rw [decide_eq_false h, decide_eq_true (by omega : (2^n * 2 - 1 - x) % 2 = 1)]
        rfl
  | succ i ih =>
    cases n with
    | zero => simp only [mask, Nat.pow_zero, Nat.sub_self, Nat.zero_sub, Nat.zero_testBit, Nat.not_lt_zero, decide_false, Bool.false_and]
    | succ n =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      rw [Nat.pow_succ] at hx
      rw [show (mask (n+1) - x) / 2 = mask n - x / 2 by
        unfold mask; rw [Nat.pow_succ]; omega, ih (by omega)]
      simp only [Nat.succ_lt_succ_iff]

theorem complement_extract {d k s : Nat} (hd : d < W) (hs : s + k ≤ 256) :
    mask k - clip d s (mask k) = clip (W - 1 - d) s (mask k) := by
  have hx : clip d s (mask k) < 2^k :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by unfold mask; have := Nat.two_pow_pos k; omega)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [complementBit hx]
  change _ = (clip (mask 256 - d) s (mask k)).testBit i
  simp only [clip, Nat.testBit_and, Nat.testBit_shiftRight, complementBit hd]
  by_cases hi : i < k
  · simp only [mask, bit_mask, decide_eq_true hi, decide_eq_true (show s+i < 256 by omega),
      Bool.and_true, Bool.true_and]
  · simp only [mask, bit_mask, decide_eq_false hi, Bool.and_false, Bool.false_and]

private def digestWord (c : Ctx) (r : Option Nat) (x : Nat) :=
  match get c x with
  | some (.hash ..) | some (.keccak ..) => true
  | _ => small c r x

private theorem digestWord_ok (h : Values c r v) {x} (e : digestWord c r x = true) : v x < W := by
  unfold digestWord at e
  split at e
  · exact h.hash (by assumption)
  · exact h.keccak (by assumption)
  · exact small_ok h e

private def complement (c : Ctx) (r : Option Nat) (w a b : Nat) : Bool :=
  match lit c a, get c b, get c w with
  | some m, some (.op .and [u,p]), some (.op .and [z,q]) =>
    match get c u, get c z with
    | some (.op .shr [s,x]), some (.op .shr [t,y]) =>
      match lit c s with
      | some j =>
        let k := m.log2 + 1
        decide (k ≤ 256 ∧ j + k ≤ 256) && m == mask k && p == a && q == a &&
          t == s && isOp c y .not [x] && digestWord c r x
      | none => false
    | _, _ => false
  | _, _, _ => false

private theorem complement_ok (h : Values c r v) {w a b} (e : complement c r w a b = true) :
    v w = (v a + W - v b) % W := by
  unfold complement at e
  split at e <;> try contradiction
  rename_i m u p z q ha hb hw
  split at e <;> try contradiction
  rename_i s x t y hu hz
  split at e <;> try contradiction
  rename_i j hj
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨hk,hs⟩,hm⟩,rfl⟩,rfl⟩,rfl⟩,hy⟩,hx⟩ := e
  have lt : j < 256 := by omega
  simp only [h.op hw, h.op hb, h.op hu, h.op hz, h.eqOp hy, h.litEq hj, h.litEq ha,
    List.map, Op.eval, ite_eq_left lt, ← Nat.shiftRight_eq_div_pow]
  have bound : m < W := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    unfold mask at hm; unfold W; omega
  have key := complement_extract (digestWord_ok h hx) hs
  rw [← hm] at key
  unfold clip at key
  have le : (v x >>> j &&& m) ≤ m := Nat.and_le_right
  change ((W - 1 - v x) >>> j &&& m) = (m + W - (v x >>> j &&& m)) % W
  rw [← key, show m + W - (v x >>> j &&& m) = m - (v x >>> j &&& m) + W by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem productOverflow (a b : Nat) :
    wand (wiszero (wiszero a)) (wiszero (weq (wdiv (wmul a b) a) b)) =
      if a*b < W then 0 else 1 := by
  by_cases z : a = 0
  · subst a
    simp [wand, wiszero, weq, wdiv, W]
  have pos := Nat.pos_of_ne_zero z
  simp only [wand, wiszero, weq, wdiv, wmul, W, ite_eq_right z]
  by_cases lt : a*b < 2^256
  · rw [Nat.mod_eq_of_lt lt, Nat.mul_div_cancel_left _ pos]
    simp [lt]
  · have q := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le
      (Nat.mod_lt (a*b) (show 0 < 2^256 by decide)) (show 2^256 ≤ b*a by rw [Nat.mul_comm]; omega))
    simp [Nat.ne_of_lt q, lt]

/-- The wrapped product divides back exactly iff it did not wrap.
    This also holds for unconstrained natural-valued frame inputs. -/
theorem squareOverflow (y : Nat) :
    wand (wiszero (wiszero y)) (wiszero (weq (wdiv (wmul y y) y) y)) =
      wiszero (wiszero (wshr 128 y)) := by
  rw [productOverflow]
  have width : 2^128 * 2^128 = W := by decide
  simp only [wiszero, wshr, ite_eq_left (show 128 < 256 by decide)]
  by_cases lt : y < 2^128
  · rw [ite_eq_left (show y*y < W by rw [← width]; exact Nat.mul_lt_mul_of_lt_of_lt lt lt), Nat.div_eq_of_lt lt]
    rfl
  · have le := Nat.le_of_not_gt lt
    have wrap := Nat.mul_le_mul le le
    rw [width] at wrap
    have nz := (Nat.le_div_iff_mul_le (show 0 < 2^128 by decide)).mpr
      (show 1 * 2^128 ≤ y by simpa using le)
    rw [ite_eq_right (Nat.not_lt.mpr wrap), ite_eq_right (show y / 2^128 ≠ 0 by omega)]
    rfl

def square (c : Ctx) (w a b : Nat) : Bool :=
  match get c a, get c b, get c w with
  | some (.op .iszero [z]), some (.op .iszero [e]), some (.op .iszero [i]) =>
    match get c e, get c i with
    | some (.op .eq [q,y]), some (.op .iszero [s]) =>
      match get c q, get c s with
      | some (.op .div [p,d]), some (.op .shr [k,x]) =>
        d == y && x == y && lit c k == some 128 && isOp c z .iszero [y] && isOp c p .mul [y,y]
      | _, _ => false
    | _, _ => false
  | _, _, _ => false

theorem square_ok (h : Values c r v) {w a b} (e : square c w a b = true) :
    v w = v a &&& v b := by
  unfold square at e
  split at e <;> try contradiction
  rename_i ha hb hw
  split at e <;> try contradiction
  rename_i he hi
  split at e <;> try contradiction
  rename_i hq hs
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨rfl,rfl⟩,hk⟩,hz⟩,hp⟩ := e
  simp only [h.op ha, h.op hb, h.op hw, h.op he, h.op hi, h.op hq, h.op hs,
    h.litEq hk, h.eqOp hz, h.eqOp hp, List.map, Op.eval]
  exact (squareOverflow _).symm

private def productTest (c : Ctx) (w a b : Nat) : Bool :=
  match get c a, get c b, get c w with
  | some (.op .iszero [z]), some (.op .iszero [e]), some (.op .iszero [t]) => isOp c t .or [z,e]
  | some (.op .iszero [z]), some (.op .iszero [e]), some (.op .lt [l,x]) =>
    match get c e with
    | some (.op .eq [q,y]) =>
      match get c q, lit c y with
      | some (.op .div [p,d]), some k =>
        d == x && isOp c z .iszero [x] && k != 0 && lit c l == some ((W-1)/k) &&
        (isOp c p .mul [x,y] || isOp c p .mul [y,x])
      | _, _ => false
    | _ => false
  | _, _, _ => false

private theorem productTest_ok (h : Values c r v) {w a b} (e : productTest c w a b = true) :
    v w = v a &&& v b := by
  unfold productTest at e
  split at e <;> try contradiction
  · rename_i ha hb hw
    simp only [h.op ha, h.op hb, h.op hw, h.eqOp e, List.map, Op.eval]
    change (if _ ||| _ = 0 then _ else _) = _
    simp only [Nat.or_eq_zero_iff]
    split <;> split <;> split <;> first | rfl | simp_all
  · rename_i ha hb hw
    split at e <;> try contradiction
    rename_i he
    split at e <;> try contradiction
    rename_i p d k hq hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at e
    obtain ⟨⟨⟨⟨rfl,hz⟩,pos⟩,hl⟩,hp⟩ := e
    have bound (x : Nat) : (W-1)/k < x ↔ W ≤ x*k := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero pos)]
      unfold W
      constructor <;> intro <;> omega
    rcases hp with hp | hp <;>
      simp only [h.op ha, h.op hb, h.op hw, h.op he, h.op hq, h.eqOp hz, h.eqOp hp,
        h.litEq hl, h.litEq hk, List.map, Op.eval, bound]
    all_goals
      try rw [Nat.mul_comm k]
      rw [show ∀ x, (if W ≤ x*k then 1 else 0) = (if x*k < W then 0 else 1) from
        fun x => by
          by_cases l : x*k < W
          · rw [ite_eq_right (Nat.not_le.mpr l), ite_eq_left l]
          · rw [ite_eq_left (Nat.le_of_not_gt l), ite_eq_right l]]
      exact (productOverflow _ _).symm

-- Use a single wrapped subtraction for an absolute difference test.
-- The second operand may be an arbitrary natural in a frame proof.
private theorem near (x y : Nat) (hx : x < W) :
    ((y + W - x) % W + (if y < x then 1 else 0)) % W < 2 ↔
      (if (if x < y then 1 else 0) = 0 then (x + W - y) % W else (y + W - x) % W) < 2 := by
  by_cases lt : y < x
  · rw [ite_eq_left lt, ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt lt)), ite_eq_left rfl,
      Nat.mod_eq_of_lt (show y + W - x < W by omega),
      show x + W - y = x - y + W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show x-y < W by omega)]
    by_cases adj : x = y+1
    · rw [show y + W - x + 1 = W by omega, Nat.mod_self]
      constructor <;> intro <;> omega
    · rw [Nat.mod_eq_of_lt (show y + W - x + 1 < W by omega)]
      constructor <;> intro <;> omega
  · rw [ite_eq_right lt, Nat.add_zero, Nat.mod_mod]
    by_cases eq : x = y
    · subst y; simp
    · simp [show x < y by omega]

private def nearby (c : Ctx) (r : Option Nat) (w t k : Nat) : Bool :=
  match get c t, get c w with
  | some (.ite i a b), some (.op .lt [sum,l]) =>
    match get c i, get c sum with
    | some (.op .lt [x,y]), some (.op .add [d,z]) =>
      l == k && lit c k == some 2 && d == a && small c r x &&
      isOp c a .sub [y,x] && isOp c b .sub [x,y] && isOp c z .lt [y,x]
    | _, _ => false
  | _, _ => false

private theorem nearby_ok (h : Values c r v) {w t k} (e : nearby c r w t k = true) :
    v w = Op.lt.eval [v t, v k] := by
  unfold nearby at e
  split at e <;> try contradiction
  rename_i ht hw
  split at e <;> try contradiction
  rename_i hi hs
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨rfl,hk⟩,rfl⟩,hx⟩,ha⟩,hb⟩,hz⟩ := e
  simp only [h.branch ht, h.op hi, h.op hw, h.op hs, h.litEq hk, h.eqOp ha,
    h.eqOp hb, h.eqOp hz, List.map, Op.eval, near _ _ (small_ok h hx)]

def basic (c : Ctx) (r : Option Nat) (w : Nat) : Op → List Nat → Bool
  | .add, [a,b] => (a == b && twice c w a) ||
      (lit c a == some 0 && w == b && small c r b) || (lit c b == some 0 && w == a && small c r a)
  | .sub, [a,b] => complement c r w a b || cancel c r w a b || (lit c b == some 0 && w == a && small c r a)
  | .mul, [a,b] => isOp c w .mul [b,a] ||
      (lit c a == some 2 && twice c w b) || (lit c b == some 2 && twice c w a) ||
      (lit c a == some 1 && w == b && small c r b) || (lit c b == some 1 && w == a && small c r a)
  | .shl, [s,a] => lit c s == some 0 && w == a && small c r a
  | .shr, [s,a] =>
    match lit c s with
    | some d => (d == 0 && w == a) ||
        (decide (d < 256) && fits c a d (mask 256) && slice c w 16 a d (mask 256))
    | none => false
  | .and, [a,b] => square c w a b || productTest c w a b ||
    match lit c b, lit c a with
    | some m, _ => slice c w 16 a 0 m || narrow c w a m
    | _, some m => slice c w 16 b 0 m || narrow c w b m
    | _, _ => false
  | .xor, [a,b] => (lit c a == some 0 && w == b) || (lit c b == some 0 && w == a)
  | .or, [a,t] =>
    (lit c a == some 0 && w == t) || (lit c t == some 0 && w == a) ||
    match get c t, get c w with
    | some (.op .or [b,d]), some (.op .or [p,q]) => d == q && isOp c p .or [a,b]
    | _, _ => false
  | .eq, [a,b] => (lit c b == some 0 && isOp c w .iszero [a]) ||
      (lit c a == some 0 && isOp c w .iszero [b]) ||
      (lit c b == some 1 && w == a && flag c w) ||
      (lit c a == some 1 && w == b && flag c w)
  | .lt, [a,b] => nearby c r w a b
  | .iszero, [a] => isOp c a .iszero [w] && flag c w
  | .mod, [a,m] => (w == a && (reduced c a m || belowMod c a m)) || fuseAdd c w a m
  | .mulmod, [x,y,m] => modular c w .mulmod x y m || delayed c w .mulmod x y m
  | .addmod, [x,y,m] => modular c w .addmod x y m || delayed c w .addmod x y m
  | _, _ => false

theorem basic_ok (h : Values c r v) {w o xs} (e : basic c r w o xs = true) :
    v w = o.eval (xs.map v) := by
  unfold basic at e
  split at e
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with (⟨rfl,t⟩ | ⟨⟨a,rfl⟩,s⟩) | ⟨⟨a,rfl⟩,s⟩
    · simp [twice_ok h t, Op.eval, Nat.mul_two]
    all_goals simp [h.litEq a, Op.eval, Nat.mod_eq_of_lt (small_ok h s)]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with (t | t) | ⟨⟨a,rfl⟩,s⟩
    · exact complement_ok h t
    · exact cancel_ok h t
    · simp [h.litEq a, Op.eval, Nat.mod_eq_of_lt (small_ok h s)]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with (((t | ⟨a,t⟩) | ⟨a,t⟩) | ⟨⟨a,rfl⟩,s⟩) | ⟨⟨a,rfl⟩,s⟩
    · simp [h.eqOp t, Op.eval, Nat.mul_comm]
    · simp [twice_ok h t, h.litEq a, Op.eval, Nat.mul_comm]
    · simp [twice_ok h t, h.litEq a, Op.eval]
    all_goals simp [h.litEq a, Op.eval, Nat.mod_eq_of_lt (small_ok h s)]
  · simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨⟨a,rfl⟩,s⟩ := e
    simp [h.litEq a, Op.eval, Nat.mod_eq_of_lt (small_ok h s)]
  · split at e
    · rename_i d hd
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
      rcases e with ⟨rfl,rfl⟩ | ⟨⟨lt,hf⟩,hs⟩
      · simp [h.litEq hd, Op.eval]
      · simp only [List.map, Op.eval, h.litEq hd, ite_eq_left lt, slice_ok h w _ _ _ _ hs, fits_ok h hf,
          Nat.shiftRight_eq_div_pow]
    · cases e
  · rename_i a b
    change v w = v a &&& v b
    rcases Bool.or_eq_true_iff.mp e with e | e
    · exact (Bool.or_eq_true_iff.mp e).elim (square_ok h) (productTest_ok h)
    split at e
    · rename_i m hm
      rw [h.litEq hm]; exact (Bool.or_eq_true_iff.mp e).elim (slice_ok h w _ _ _ _) (narrow_ok h)
    · rename_i m hm _
      rw [Nat.and_comm, h.litEq hm]; exact (Bool.or_eq_true_iff.mp e).elim (slice_ok h w _ _ _ _) (narrow_ok h)
    · cases e
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> simp [h.litEq a, Op.eval]
  · rcases Bool.or_eq_true_iff.mp e with e | e
    · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
      rcases e with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> simp [h.litEq a, Op.eval]
    split at e
    · rename_i b d p q ht hw
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      simp [h.op ht, h.op hw, h.eqOp e.2, e.1, Op.eval, Nat.or_assoc]
    · cases e
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with ((⟨a,b⟩ | ⟨a,b⟩) | ⟨⟨a,rfl⟩,f⟩) | ⟨⟨a,rfl⟩,f⟩
    · simp [h.eqOp b, h.litEq a, Op.eval]
    · simp [h.eqOp b, h.litEq a, Op.eval, eq_comm]
    all_goals rcases flag_ok h f with t | t <;> simp [h.litEq a, Op.eval, t]
  · exact nearby_ok h e
  · obtain ⟨ha,f⟩ := Bool.and_eq_true_iff.mp e
    rcases flag_ok h f with t | t <;> simp [h.eqOp ha, Op.eval, t]
  · rcases Bool.or_eq_true_iff.mp e with e | e
    · simp only [Bool.and_eq_true, beq_iff_eq] at e
      rw [e.1]; exact ((Bool.or_eq_true_iff.mp e.2).elim (reduced_ok h) (belowMod_ok h)).symm
    · exact fuseAdd_ok h e
  · exact (Bool.or_eq_true_iff.mp e).elim (modular_ok h (.inr rfl)) (delayed_ok h (.inr rfl))
  · exact (Bool.or_eq_true_iff.mp e).elim (modular_ok h (.inl rfl)) (delayed_ok h (.inl rfl))
  · cases e

/-- Fold through the actual word semantics, including overshifts and
    zero divisors. Do not reduce an exponent supplied by the witness. -/
def constant (c : Ctx) (w : Nat) (o : Op) (xs : List Nat) : Bool :=
  match lit c w, xs.mapM (lit c) with
  | some n, some ys => o != .exp && n == o.eval ys
  | _, _ => false

private theorem literals (h : Values c r v) : ∀ (xs ys : List Nat),
    xs.mapM (lit c) = some ys → xs.map v = ys
  | [], _, e => by cases e; rfl
  | x::xs, _, e => by
    cases ha : lit c x <;> cases hb : xs.mapM (lit c) <;> simp [List.mapM_cons,ha,hb] at e
    rw [← e,List.map_cons,h.litEq ha,literals h xs _ hb]

def power (c : Ctx) (s p : Nat) : Bool :=
  match lit c p with
  | some n => match lit c s with
    | some k => decide (k < 256) && n == 2^k
    | _ => false
  | none => match get c p, upper c 12 s with
    | some (.op .shl [t,u]), some k => t == s && lit c u == some 1 && decide (k < 256)
    | _,_ => false

theorem power_ok (h : Values c r v) {s p} (e : power c s p = true) :
    v s < 256 ∧ v p = 2 ^ v s := by
  unfold power at e
  split at e
  · rename_i n hn
    split at e
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
      rw [h.litEq hn, h.litEq hk]
      exact e
    · cases e
  · split at e
    · rename_i t u k hp hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e
      have lt := Nat.lt_of_le_of_lt (upper_ok h 12 s k hk) e.2
      have fits : 2 ^ v s < W := Nat.lt_of_le_of_lt
        (Nat.pow_le_pow_right (by decide) (show v s ≤ 255 from Nat.le_of_lt_succ lt)) (by decide)
      exact ⟨lt, by simp [h.op hp,e.1.1,h.litEq e.1.2,Op.eval,lt,Nat.mod_eq_of_lt fits]⟩
    · cases e

/-- MUL and SHL both truncate the product. Even a scaled index whose
    input is an arbitrary natural only needs a bound on the shift. -/
theorem mul_power (x k : Nat) (lt : k < 256) :
    Op.eval .shl [k,x] = Op.eval .mul [x,2^k] := by
  simp [Op.eval,lt]

def strength (c : Ctx) (w : Nat) (o : Op) (xs : List Nat) : Bool :=
  match o, xs, get c w with
  | .div, [x,p], some (.op .shr [s,y]) => x == y && power c s p
  | .mul, [x,p], some (.op .shl [s,y]) =>
    (x == y && power c s p) || (p == y && power c s x)
  | _,_,_ => false

theorem strength_ok (h : Values c r v) {w o xs} (e : strength c w o xs = true) :
    v w = o.eval (xs.map v) := by
  unfold strength at e
  split at e
  · rename_i x p s y hw
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    obtain ⟨lt,eq⟩ := power_ok h e.2
    simp only [h.op hw,← e.1,eq,List.map,Op.eval,ite_eq_left lt,ite_eq_right (Nat.ne_of_gt (Nat.two_pow_pos (v s)))]
  · rename_i x p s y hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with ⟨rfl,hp⟩ | ⟨rfl,hp⟩ <;> obtain ⟨lt,eq⟩ := power_ok h hp <;>
      rw [h.op hw, List.map_cons, List.map_cons, List.map_nil, mul_power _ _ lt] <;>
      simp [eq,Op.eval,Nat.mul_comm]
  · cases e

def step (c : Ctx) (r : Option Nat) (w : Nat) (o : Op) (xs : List Nat) :=
  basic c r w o xs || strength c w o xs || constant c w o xs

theorem step_ok (h : Values c r v) {w o xs} (e : step c r w o xs = true) :
    v w = o.eval (xs.map v) := by
  simp only [step,Bool.or_eq_true] at e
  rcases e with (e|e)|e
  · exact basic_ok h e
  · exact strength_ok h e
  unfold constant at e
  split at e
  · rename_i n ys hn hy
    rw [h.litEq hn,literals h xs ys hy]
    exact eq_of_beq (Bool.and_eq_true_iff.mp e).2
  · cases e

end Adder.Kernel.Simplify
