/- Conditions, word bounds and their soundness proofs for Ap. -/
import Adder.Surface.Expr
import Adder.Surface.For
import Adder.Surface.PlainProps

namespace Adder

/-- A test of two numbers, or tests joined by `¬`, `∨` and `∧`. -/
inductive Cnd where
  | lt (a b : E)
  | le (a b : E)
  | eq (a b : E)
  | not (c : Cnd)
  | or (a b : Cnd)
  | and (a b : Cnd)

/-- That the test holds. -/
def Cnd.holds (μ : Nat) (cd : Call) : Cnd → Trie Nat → Nat → Prop
  | .lt a b, ctx, r => a.den μ cd ctx r < b.den μ cd ctx r
  | .le a b, ctx, r => a.den μ cd ctx r ≤ b.den μ cd ctx r
  | .eq a b, ctx, r => a.den μ cd ctx r = b.den μ cd ctx r
  | .not c, ctx, r => ¬ c.holds μ cd ctx r
  | .or a b, ctx, r => a.holds μ cd ctx r ∨ b.holds μ cd ctx r
  | .and a b, ctx, r => a.holds μ cd ctx r ∧ b.holds μ cd ctx r

/-- Decided as Lean decides the function's own test. -/
def Cnd.dec (μ : Nat) (cd : Call) : (c : Cnd) → (ctx : Trie Nat) → (r : Nat) → Decidable (c.holds μ cd ctx r)
  | .lt a b, ctx, r => Nat.decLt (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .le a b, ctx, r => Nat.decLe (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .eq a b, ctx, r => instDecidableEqNat (a.den μ cd ctx r) (b.den μ cd ctx r)
  | .not c, ctx, r => @instDecidableNot _ (c.dec μ cd ctx r)
  | .or a b, ctx, r => @instDecidableOr _ _ (a.dec μ cd ctx r) (b.dec μ cd ctx r)
  | .and a b, ctx, r => @instDecidableAnd _ _ (a.dec μ cd ctx r) (b.dec μ cd ctx r)

instance (μ : Nat) (cd : Call) (c : Cnd) (ctx : Trie Nat) (r : Nat) : Decidable (c.holds μ cd ctx r) :=
  c.dec μ cd ctx r

/-- The number 0 as it is written. -/
def E.isZero : E → Bool
  | .num c => Nat.beq c 0
  | _ => false

mutual
/-- A word that is not zero exactly where the test holds. -/
def Cnd.word : Cnd → E
  | .lt a b => .op2 .lt a b
  | .le a b => .op1 .iszero (.op2 .lt b a)
  | .eq a b => cond b.isZero (.op1 .iszero a) (.op2 .eq a b)
  | .not c => c.nword
  | .or a b => .op2 .or a.word b.word
  | .and a b => .op1 .iszero (.op2 .or a.nword b.nword)
/-- A word that is not zero exactly where the test fails. -/
def Cnd.nword : Cnd → E
  | .lt a b => .op1 .iszero (.op2 .lt a b)
  | .le a b => .op2 .lt b a
  | .eq a b => cond b.isZero a (.op1 .iszero (.op2 .eq a b))
  | .not c => c.word
  | .or a b => .op1 .iszero (.op2 .or a.word b.word)
  | .and a b => .op2 .or a.nword b.nword
end

/-- Nat's own operations. -/
inductive NOp where
  | add | mul | sub

def NOp.den : NOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .mul, a, b => a * b
  | .sub, a, b => a - b

/-- Word representation of bounded Nat operations. Subtraction saturates at zero. -/
def natE : NOp → E → E → E
  | .add, a, b => .op2 .add a b
  | .mul, a, b => .op2 .mul a b
  | .sub, a, b => .ite (.op2 .lt a b) (.num 0) (.op2 .sub a b)

/-- How a turn ends: it breaks where the first number it gives is not 0. -/
def stepOf {σ : Type} (m : Nat) (s : σ) : ForInStep σ :=
  match m with
  | 0 => .yield s
  | _ + 1 => .done s

/-- A bound of an operation's result from its operands'. -/
def hi1 : Op → Option Nat
  | .iszero => some 1
  | .not => some (W - 1)
  | .clz => some 256
  | _ => none

def hiMin (hx hy : Option Nat) : Option Nat :=
  match hx, hy with
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

def hi2 (o : Op) (hx hy : Option Nat) : Option Nat :=
  match o with
  | .lt | .eq | .slt => some 1
  | .byte => some 255
  | .or | .xor =>
    match hx, hy with
    | some x, some y => if x < W ∧ y < W then some (W - 1) else none
    | _, _ => none
  | .add => some (match hx, hy with | some x, some y => min (x + y) (W - 1) | _, _ => W - 1)
  | .mul => some (match hx, hy with | some x, some y => min (x * y) (W - 1) | _, _ => W - 1)
  | .sub | .sdiv | .smod | .exp | .sar => some (W - 1)
  | .and | .mod => hiMin hx hy
  | .div => hx
  | .shl => some (W - 1)
  | .shr => hy
  | _ => none

/-- A number the expression does not pass, where the bounds `B` of the
    variables say one. -/
def E.hi (B : Trie Nat) : E → Option Nat
  | .var n => B.get n
  | .num c => some c
  | .arg _ | .read _ | .size | .value | .hash1 _ | .hash2 _ _ | .hashOf _ _ => some (W - 1)
  | .op1 o _ => hi1 o
  | .op2 o a b => hi2 o (a.hi B) (b.hi B)
  | .op3 _ _ _ m => m.hi B
  | .ite _ x y =>
    match x.hi B, y.hi B with
    | some p, some q => some (max p q)
    | _, _ => none
  | _ => none

/-- `B` with variable `d` bounded, where a bound is known. -/
def bput (B : Trie Nat) (d : Nat) : Option Nat → Trie Nat
  | some h => B.put (d + 1) d h
  | none => B

/-- What a test that did not hold says: `s < g` where the flag is set, else `s ≤ g`. -/
def Cnd.fails : Cnd → Option (Bool × E × E)
  | .eq flag zero =>
    match flag, zero with
    | .op2 .lt a b, .num 0 => some (true, a, b)
    | .op1 .iszero (.op2 .lt b a), .num 0 => some (false, a, b)
    | _, _ => none
  | .lt a b => some (false, b, a)
  | .le a b => some (true, b, a)
  | .not (.lt a b) => some (true, a, b)
  | .not (.le a b) => some (false, a, b)
  | _ => none

/-- The bounds once a requirement of `c` passed: a variable below, or not
    above, something bounded is bounded. -/
def lower (B : Trie Nat) (d : Nat) : E → Option Nat → Trie Nat
  | .var n, some new =>
    cond (decide (n < d)) (B.put (n + 1) n (match B.get n with | some o => min o new | none => new)) B
  | _, _ => B

def learnB (c : Cnd) (B : Trie Nat) (d : Nat) : Trie Nat :=
  match c.fails with
  | some (st, s, g) => lower B d s (match g.hi B with | some h => some (cond st (h - 1) h) | none => none)
  | none => B

def natOk (o : NOp) (a b : E) (B : Trie Nat) : Bool :=
  match o, a.hi B, b.hi B with
  | .add, some p, some q => decide (p + q < W)
  | .mul, some p, some q => decide (p * q < W)
  | .sub, some p, _ => decide (p < W)
  | _, _, _ => false

def natHi (o : NOp) (a b : E) (B : Trie Nat) : Nat :=
  match o, a.hi B, b.hi B with
  | .add, some p, some q => p + q
  | .mul, some p, some q => p * q
  | .sub, some p, _ => p
  | _, _, _ => 0

/-- What a variable is: 0 where no binding names it. -/
def val (ctx : Trie Nat) (n : Nat) : Nat :=
  match ctx.get n with
  | some v => v
  | none => 0

/-- `ctx'` has the variables below `d` as `ctx` has them. -/
def Ext (d : Nat) (ctx ctx' : Trie Nat) : Prop := ∀ n, n < d → ctx'.get n = ctx.get n

theorem Ext.refl (d : Nat) (ctx : Trie Nat) : Ext d ctx ctx := fun _ _ => rfl

theorem Ext.trans {d d' : Nat} {a b c : Trie Nat} (h : Ext d a b) (h' : Ext d' b c) (hd : d ≤ d') :
    Ext d a c := fun n hn => (h' n (Nat.lt_of_lt_of_le hn hd)).trans (h n hn)

theorem Ext.put (d : Nat) (ctx : Trie Nat) {d' : Nat} (v : Nat) (hd : d ≤ d') :
    Ext d ctx (ctx.put (d' + 1) d' v) :=
  fun _ hn => Trie.get_put_other v _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hn hd))

theorem Ext.val {d : Nat} {ctx ctx' : Trie Nat} (h : Ext d ctx ctx') {n : Nat} (hn : n < d) :
    val ctx' n = val ctx n := by
  unfold Adder.val; rw [h n hn]

theorem evar_den (μ : Nat) (cd : Call) (n : Nat) (ctx : Trie Nat) (r : Nat) :
    (E.var n).den μ cd ctx r = val ctx n := by
  simp only [E.den]; rfl

/-- The bounds hold: each is of a variable below `d`, which does not pass it. -/
def Inv (B : Trie Nat) (d : Nat) (ctx : Trie Nat) : Prop :=
  ∀ n h, B.get n = some h → n < d ∧ val ctx n ≤ h

theorem Inv.ext {B : Trie Nat} {d d' : Nat} {ctx ctx' : Trie Nat} (h : Inv B d ctx) (hx : Ext d ctx ctx')
    (hd : d ≤ d') : Inv B d' ctx' := fun n b hb =>
  ⟨Nat.lt_of_lt_of_le (h n b hb).1 hd, by rw [hx.val (h n b hb).1]; exact (h n b hb).2⟩

theorem W_pos : 0 < W := Nat.two_pow_pos 256

theorem le_pred_W {x : Nat} (h : x < W) : x ≤ W - 1 := Nat.le_sub_one_of_lt h

theorem mod_W_le (x : Nat) : x % 2 ^ 256 ≤ W - 1 := le_pred_W (Nat.mod_lt x W_pos)

theorem hi1_sound (o : Op) (x h : Nat) (hh : hi1 o = some h) : un o x ≤ h := by
  cases o <;> first | (simp only [hi1, reduceCtorEq] at hh; done) | skip
  all_goals have := Option.some.inj hh; subst this
  · show wiszero x ≤ 1
    unfold wiszero; split <;> decide
  · exact Nat.sub_le _ _
  · show clzW x ≤ 256
    unfold clzW; dsimp only; split <;> omega

theorem hi2_sound (o : Op) (x y : Nat) (hx hy : Option Nat) (h : Nat)
    (sx : ∀ p, hx = some p → x ≤ p) (sy : ∀ q, hy = some q → y ≤ q) (hh : hi2 o hx hy = some h) :
    bin o x y ≤ h := by
  cases o <;> first | (simp only [hi2, reduceCtorEq] at hh; done) | skip
  · -- add
    have := Option.some.inj hh; subst this
    show wadd x y ≤ _
    unfold wadd
    cases hx with
    | none => exact mod_W_le _
    | some p =>
      cases hy with
      | none => exact mod_W_le _
      | some q =>
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add (sx p rfl) (sy q rfl)), mod_W_le _⟩
  · -- mul
    have := Option.some.inj hh; subst this
    show wmul x y ≤ _
    unfold wmul
    cases hx with
    | none => exact mod_W_le _
    | some p =>
      cases hy with
      | none => exact mod_W_le _
      | some q =>
        exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul (sx p rfl) (sy q rfl)), mod_W_le _⟩
  · -- sub
    have := Option.some.inj hh; subst this
    exact mod_W_le _
  · -- div
    show wdiv x y ≤ h
    have hxp : x ≤ h := sx h hh
    unfold wdiv
    split
    · exact Nat.zero_le _
    · exact Nat.le_trans (Nat.div_le_self _ _) hxp
  · -- sdiv
    have := Option.some.inj hh; subst this
    simp only [bin, sdivW, signed]
    split <;> (try split) <;> first | exact Nat.zero_le _ | exact mod_W_le _
  · -- mod
    have hxy : wmod x y ≤ min x y := by
      unfold wmod
      split
      · exact Nat.zero_le _
      · exact Nat.le_min.mpr ⟨Nat.mod_le _ _, Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›))⟩
    apply Nat.le_trans hxy
    cases hx with
    | none => exact Nat.le_trans (Nat.min_le_right _ _) (sy h hh)
    | some p =>
      cases hy with
      | none => have := Option.some.inj hh; subst this; exact Nat.le_trans (Nat.min_le_left _ _) (sx p rfl)
      | some q => have := Option.some.inj hh; subst this; exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) (sx p rfl), Nat.le_trans (Nat.min_le_right _ _) (sy q rfl)⟩
  · -- smod
    have := Option.some.inj hh; subst this
    simp only [bin, smodW, signed]
    split <;> (try split) <;> first | exact Nat.zero_le _ | exact mod_W_le _
  · -- exp
    have := Option.some.inj hh; subst this
    exact mod_W_le _
  · -- lt
    have := Option.some.inj hh; subst this
    show wlt x y ≤ 1
    unfold wlt; split <;> decide
  · -- slt
    have := Option.some.inj hh; subst this
    simp only [bin, sltW]; split <;> (try split) <;> decide
  · -- eq
    have := Option.some.inj hh; subst this
    show weq x y ≤ 1
    unfold weq; split <;> decide
  · -- and
    show Nat.land x y ≤ h
    cases hx with
    | none => exact Nat.le_trans Nat.and_le_right (sy h hh)
    | some p =>
      cases hy with
      | none => have := Option.some.inj hh; subst this; exact Nat.le_trans Nat.and_le_left (sx p rfl)
      | some q =>
        have := Option.some.inj hh; subst this
        exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left (sx p rfl), Nat.le_trans Nat.and_le_right (sy q rfl)⟩
  · -- or
    simp only [hi2] at hh
    split at hh <;> try contradiction
    split at hh <;> try contradiction
    rename_i p q hlt
    have := Option.some.inj hh; subst this
    exact le_pred_W (Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (sx p rfl) hlt.1)
      (Nat.lt_of_le_of_lt (sy q rfl) hlt.2))
  · -- xor
    simp only [hi2] at hh
    split at hh <;> try contradiction
    split at hh <;> try contradiction
    rename_i p q hlt
    have := Option.some.inj hh; subst this
    exact le_pred_W (Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (sx p rfl) hlt.1)
      (Nat.lt_of_le_of_lt (sy q rfl) hlt.2))
  · -- shl
    have := Option.some.inj hh; subst this
    show wshl x y ≤ _
    unfold wshl
    split
    · exact mod_W_le _
    · exact Nat.zero_le _
  · -- shr
    show wshr x y ≤ h
    have hyq : y ≤ h := sy h hh
    unfold wshr
    split
    · exact Nat.le_trans (Nat.div_le_self _ _) hyq
    · exact Nat.zero_le _
  · -- sar
    have := Option.some.inj hh; subst this
    simp only [bin, sarW]
    split <;> (try split)
    · exact Nat.sub_le _ _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.div_le_self _ _) (le_pred_W
        (Nat.lt_trans (Nat.lt_of_not_ge ‹_›) (by decide : 2 ^ 255 < W)))
    · exact Nat.zero_le _
  · -- byte
    have := Option.some.inj hh; subst this
    simp only [bin, wbyte]; split
    · exact Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide : 0 < 256))
    · exact Nat.zero_le _

theorem ter_le (o : Op) (a b m : Nat) : ter o a b m ≤ m := by
  cases o <;> first | exact Nat.zero_le _ | skip
  · show waddmod a b m ≤ m; unfold waddmod
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›))
  · show wmulmod a b m ≤ m; unfold wmulmod
    split
    · exact Nat.zero_le _
    · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›))

theorem hi_sound (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) :
    ∀ (e : E) (h : Nat), e.hi B = some h → e.den μ cd ctx r ≤ h := by
  intro e
  induction e with
  | var n => intro h hh; rw [evar_den]; exact (hi n h hh).2
  | num c => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact Nat.le_refl _
  | arg o => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact le_pred_W (Call.word_lt cd o)
  | read a _ =>
    intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact le_pred_W (Call.word_lt cd _)
  | size => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | hash1 _ _ | hash2 _ _ _ _ | hashOf _ _ _ =>
    intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | value => intro h hh; have := Option.some.inj hh; subst this; simp only [E.den]; exact mod_W_le _
  | op1 o a _ => intro h hh; simp only [E.den]; exact hi1_sound o _ h hh
  | op3 o a b m _ _ ihm =>
    intro h hh
    simp only [E.den]
    exact Nat.le_trans (ter_le _ _ _ _) (ihm h hh)
  | op2 o a b iha ihb => intro h hh; simp only [E.den]; exact hi2_sound o _ _ _ _ h iha ihb hh
  | ite c x y _ ihx ihy =>
    intro h hh
    simp only [E.hi] at hh
    simp only [E.den]
    cases hx : x.hi B with
    | none => rw [hx] at hh; simp only [reduceCtorEq] at hh
    | some p =>
      cases hy : y.hi B with
      | none => rw [hx, hy] at hh; simp only [reduceCtorEq] at hh
      | some q =>
        rw [hx, hy] at hh
        have := Option.some.inj hh; subst this
        unfold choose
        split
        · exact Nat.le_trans (ihy q hy) (Nat.le_max_right _ _)
        · exact Nat.le_trans (ihx p hx) (Nat.le_max_left _ _)
  | _ => intro h hh; simp only [E.hi, reduceCtorEq] at hh

theorem bput_inv {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) (ho : Option Nat) (v : Nat)
    (hv : ∀ h, ho = some h → v ≤ h) : Inv (bput B d ho) (d + 1) (ctx.put (d + 1) d v) := by
  cases ho with
  | none => exact hi.ext (Ext.put d ctx v (Nat.le_refl _)) (Nat.le_succ _)
  | some h0 =>
    intro n h hn
    by_cases hnd : n = d
    · subst hnd
      have hn' : (B.put (n + 1) n h0).get n = some h := hn
      rw [Trie.get_put_same h0 _ _ _ (Nat.lt_succ_self _)] at hn'
      have := Option.some.inj hn'; subst this
      refine ⟨Nat.lt_succ_self _, ?_⟩
      unfold val; rw [Trie.get_put_same v _ _ _ (Nat.lt_succ_self _)]
      exact hv _ rfl
    · have hn' : (B.put (d + 1) d h0).get n = some h := hn
      rw [Trie.get_put_other h0 _ _ _ _ hnd] at hn'
      refine ⟨Nat.lt_succ_of_lt (hi n h hn').1, ?_⟩
      unfold val; rw [Trie.get_put_other v _ _ _ _ hnd]
      exact (hi n h hn').2

theorem isZero_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (b : E), b.isZero = true → b.den μ cd ctx r = 0
  | .num c, h => by simp only [E.den]; exact Nat.eq_of_beq_eq_true h

/-- An OR of two words is zero exactly where both are. -/
theorem lor_zero (x y : Nat) : Nat.lor x y = 0 ↔ x = 0 ∧ y = 0 := by
  show x ||| y = 0 ↔ _
  exact Nat.or_eq_zero_iff

theorem wiszero_zero (x : Nat) : wiszero x = 0 ↔ x ≠ 0 := by
  unfold wiszero
  split <;> simp [*]

/-- A test's word is zero exactly where it does not hold, and the other where it does. -/
theorem word_den (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (c : Cnd),
    (c.word.den μ cd ctx r = 0 ↔ ¬ c.holds μ cd ctx r) ∧ (c.nword.den μ cd ctx r = 0 ↔ c.holds μ cd ctx r)
  | .lt a b => by
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wlt, wiszero]
      constructor <;> split <;> simp [*]
  | .le a b => by
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wlt, wiszero]
      constructor <;> split <;> simp [*] <;> omega
  | .eq a b => by
      cases hz : b.isZero with
      | true =>
        simp only [Cnd.word, Cnd.nword, Cnd.holds, hz, Bool.cond_true, E.den, un, wiszero, isZero_den μ cd ctx r b hz]
        constructor <;> try split <;> simp [*]
        all_goals trivial
      | false =>
        simp only [Cnd.word, Cnd.nword, Cnd.holds, hz, Bool.cond_false, E.den, bin, un, weq, wiszero]
        constructor <;> split <;> simp [*]
  | .not c => by
      have ih := word_den μ cd ctx r c
      simp only [Cnd.word, Cnd.nword, Cnd.holds]
      exact ⟨ih.2.trans Decidable.not_not.symm, ih.1⟩
  | .or a b => by
      have ha := word_den μ cd ctx r a
      have hb := word_den μ cd ctx r b
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wor]
      have hz := lor_zero (a.word.den μ cd ctx r) (b.word.den μ cd ctx r)
      have none : Nat.lor (a.word.den μ cd ctx r) (b.word.den μ cd ctx r) = 0 ↔
          ¬ (a.holds μ cd ctx r ∨ b.holds μ cd ctx r) :=
        hz.trans ⟨fun h hab => hab.elim (ha.1.mp h.1) (hb.1.mp h.2),
          fun h => ⟨ha.1.mpr fun x => h (.inl x), hb.1.mpr fun x => h (.inr x)⟩⟩
      refine ⟨none, (wiszero_zero _).trans ⟨fun h0 => ?_, fun h h0 => none.mp h0 h⟩⟩
      by_cases hA : a.holds μ cd ctx r
      · exact .inl hA
      · by_cases hB : b.holds μ cd ctx r
        · exact .inr hB
        · exact (h0 (hz.mpr ⟨ha.1.mpr hA, hb.1.mpr hB⟩)).elim
  | .and a b => by
      have ha := word_den μ cd ctx r a
      have hb := word_den μ cd ctx r b
      simp only [Cnd.word, Cnd.nword, Cnd.holds, E.den, bin, un, wor]
      have hz := lor_zero (a.nword.den μ cd ctx r) (b.nword.den μ cd ctx r)
      have both : Nat.lor (a.nword.den μ cd ctx r) (b.nword.den μ cd ctx r) = 0 ↔
          a.holds μ cd ctx r ∧ b.holds μ cd ctx r :=
        hz.trans ⟨fun h => ⟨ha.2.mp h.1, hb.2.mp h.2⟩, fun h => ⟨ha.2.mpr h.1, hb.2.mpr h.2⟩⟩
      exact ⟨(wiszero_zero _).trans ⟨fun h0 h => h0 (both.mpr h), fun h h0 => h (both.mp h0)⟩, both⟩

theorem fails_sound (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (c : Cnd) (st : Bool) (s g : E),
    c.fails = some (st, s, g) → ¬ c.holds μ cd ctx r →
    (st = true → s.den μ cd ctx r < g.den μ cd ctx r) ∧ s.den μ cd ctx r ≤ g.den μ cd ctx r
  | .lt a b, st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      exact ⟨fun h => Bool.noConfusion h, Nat.le_of_not_lt hn⟩
  | .le a b, st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      exact ⟨fun _ => Nat.lt_of_not_le hn, Nat.le_of_lt (Nat.lt_of_not_le hn)⟩
  | .eq flag zero, st, s, g, hf, hn => by
      simp only [Cnd.fails] at hf
      split at hf
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
        rename_i s g; have h := Decidable.not_not.mp (mt (word_den μ cd ctx r (.lt s g)).1.mpr hn)
        exact ⟨fun _ => h, Nat.le_of_lt h⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
        rename_i g s; have h := Decidable.not_not.mp (mt (word_den μ cd ctx r (.le s g)).1.mpr hn)
        exact ⟨fun h => Bool.noConfusion h, h⟩
      · contradiction
  | .not (.lt a b), st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      have : a.den μ cd ctx r < b.den μ cd ctx r := Decidable.not_not.mp hn
      exact ⟨fun _ => this, Nat.le_of_lt this⟩
  | .not (.le a b), st, s, g, hf, hn => by
      simp only [Cnd.fails, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨h1, h2, h3⟩ := hf; subst h1 h2 h3
      have : a.den μ cd ctx r ≤ b.den μ cd ctx r := Decidable.not_not.mp hn
      exact ⟨fun h => Bool.noConfusion h, this⟩
  | .not (.eq _ _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.not _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.or _ _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .not (.and _ _), _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .or _ _, _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf
  | .and _ _, _, _, _, hf, _ => by simp only [Cnd.fails, reduceCtorEq] at hf

theorem lower_inv (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx) :
    ∀ (s : E) (ho : Option Nat), (∀ h, ho = some h → s.den μ cd ctx r ≤ h) → Inv (lower B d s ho) d ctx
  | .var k, some new, hs => by
      simp only [lower]
      by_cases hk : k < d
      · simp only [hk, decide_true, Bool.cond_true]
        intro n h hn
        by_cases hnk : n = k
        · subst hnk
          rw [Trie.get_put_same _ _ _ _ (Nat.lt_succ_self _)] at hn
          have := Option.some.inj hn; subst this
          refine ⟨hk, ?_⟩
          have hle := hs new rfl
          rw [evar_den] at hle
          cases hb : B.get n with
          | none => exact hle
          | some o => exact Nat.le_min.mpr ⟨(hi n o hb).2, hle⟩
        · rw [Trie.get_put_other _ _ _ _ _ hnk] at hn
          exact hi n h hn
      · simp only [hk, decide_false, Bool.cond_false]
        exact hi
  | .var _, none, _ => hi
  | .arg _, _, _ => hi
  | .num _, _, _ => hi
  | .op1 _ _, _, _ => hi
  | .op2 _ _ _, _, _ => hi
  | .op3 _ _ _ _, _, _ => hi
  | .fadd _ _ _ _, _, _ => hi
  | .fmul _ _ _ _, _, _ => hi
  | .fneg _ _, _, _ => hi
  | .felt _, _, _ => hi
  | .pick _, _, _ => hi
  | .ite _ _ _, _, _ => hi
  | .read _, _, _ => hi
  | .size, _, _ => hi
  | .value, _, _ => hi
  | .turns, _, _ => hi
  | .hash1 _, _, _ => hi
  | .hash2 _ _, _, _ => hi
  | .hashOf _ _, _, _ => hi
  | .more _ _, _, _ => hi
  | .last, _, _ => hi

theorem learnB_inv (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat} (hi : Inv B d ctx)
    (c : Cnd) (hn : ¬ c.holds μ cd ctx r) : Inv (learnB c B d) d ctx := by
  unfold learnB
  cases hf : c.fails with
  | none => exact hi
  | some q =>
    obtain ⟨st, s, g⟩ := q
    have hs := fails_sound μ cd ctx r c st s g hf hn
    refine lower_inv μ cd r hi s _ fun h hh => ?_
    cases hg : g.hi B with
    | none => rw [hg] at hh; simp only [reduceCtorEq] at hh
    | some b =>
      rw [hg] at hh
      have := Option.some.inj hh; subst this
      have hgb := hi_sound μ cd r hi g b hg
      cases st with
      | false => exact Nat.le_trans hs.2 hgb
      | true => exact Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (hs.1 rfl) hgb)

theorem wsub_exact {a b : Nat} (ha : a < W) (hb : b ≤ a) : wsub a b = a - b := by
  unfold wsub
  rw [show 2 ^ 256 + a - b = 2 ^ 256 + (a - b) from Nat.add_sub_assoc hb _, Nat.add_mod_left]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)

/-- Nat's operation is what its words compute, and does not pass its bound. -/
theorem natE_den (μ : Nat) (cd : Call) (r : Nat) {B : Trie Nat} {d : Nat} {ctx : Trie Nat}
    (hi : Inv B d ctx) (o : NOp) (a b : E)
    (hok : natOk o a b B = true) :
    (natE o a b).den μ cd ctx r = o.den (a.den μ cd ctx r) (b.den μ cd ctx r)
      ∧ o.den (a.den μ cd ctx r) (b.den μ cd ctx r) ≤ natHi o a b B := by
  have sa := hi_sound μ cd r hi a
  have sb := hi_sound μ cd r hi b
  unfold natOk at hok
  unfold natHi
  cases o with
  | add =>
    cases ha : a.hi B with
    | none => rw [ha] at hok; exact Bool.noConfusion hok
    | some p =>
      cases hb : b.hi B with
      | none => rw [ha, hb] at hok; exact Bool.noConfusion hok
      | some q =>
        rw [ha, hb] at hok
        have hlt : p + q < W := of_decide_eq_true hok
        have hle : a.den μ cd ctx r + b.den μ cd ctx r ≤ p + q := Nat.add_le_add (sa p ha) (sb q hb)
        refine ⟨?_, hle⟩
        simp only [natE, E.den, bin, wadd, NOp.den]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)
  | mul =>
    cases ha : a.hi B with
    | none => rw [ha] at hok; exact Bool.noConfusion hok
    | some p =>
      cases hb : b.hi B with
      | none => rw [ha, hb] at hok; exact Bool.noConfusion hok
      | some q =>
        rw [ha, hb] at hok
        have hlt : p * q < W := of_decide_eq_true hok
        have hle : a.den μ cd ctx r * b.den μ cd ctx r ≤ p * q := Nat.mul_le_mul (sa p ha) (sb q hb)
        refine ⟨?_, hle⟩
        simp only [natE, E.den, bin, wmul, NOp.den]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hlt)
  | sub =>
    cases ha : a.hi B with
    | none => rw [ha] at hok; exact Bool.noConfusion hok
    | some p =>
      rw [ha] at hok
      have haW : a.den μ cd ctx r < W := Nat.lt_of_le_of_lt (sa p ha) (of_decide_eq_true hok)
      refine ⟨?_, Nat.le_trans (Nat.sub_le _ _) (sa p ha)⟩
      simp only [natE, E.den, bin, NOp.den, choose, wlt]
      by_cases hlt : a.den μ cd ctx r < b.den μ cd ctx r
      · simp only [hlt, ite_true]
        rw [ite_eq_right (by decide)]
        exact (Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)).symm
      · simp only [hlt, ite_false, ite_true]
        exact wsub_exact haW (Nat.le_of_not_lt hlt)

theorem denOuts_append (μ : Nat) (cd : Call) (ctx : Trie Nat) (r : Nat) : ∀ (xs ys : List E),
    denOuts μ cd (xs ++ ys) ctx r = denOuts μ cd xs ctx r ++ denOuts μ cd ys ctx r
  | [], _ => rfl
  | x :: xs, ys => by simp only [List.cons_append, denOuts, denOuts_append μ cd ctx r xs ys]

end Adder
