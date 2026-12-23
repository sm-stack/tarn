/- What `owe` leaves, as numbers with a sign: the account's word becomes the
   sum, and a sum that is no `int256` reverts. About the source of
   `Verified.bytecode`. The other operators have no such lemma here. -/
import Statements
import Tarn.Tx.Rules
import Tarn.Tx.Frame

namespace SignedSpec
open Tarn hiding dispatch
open Tarn.Tx

/-- The number that a word stands for in two's complement. -/
def num (x : Nat) : Int := if isNeg x then (x : Int) - W else x

private theorem yes {x : Nat} (h : 2^255 ≤ x) : isNeg x = true := decide_eq_true h
private theorem no {x : Nat} (h : ¬ 2^255 ≤ x) : isNeg x = false := decide_eq_false h

/-- The test of the checked sum, and what it says of the numbers. -/
private theorem sum_num {a b : Nat} (ha : a < W) (hb : b < W) :
    (sltW (wadd a b) a = sltW b 0 → num (wadd a b) = num a + num b) ∧
    (sltW (wadd a b) a ≠ sltW b 0 → num a + num b < -2^255 ∨ 2^255 ≤ num a + num b) := by
  have small : ¬ 2^255 ≤ 0 := by decide
  have sum : wadd a b = a + b ∧ a + b < W ∨ wadd a b = a + b - W ∧ W ≤ a + b := by
    unfold wadd
    rcases Nat.lt_or_ge (a+b) W with h | h
    · exact .inl ⟨Nat.mod_eq_of_lt h,h⟩
    · exact .inr ⟨(Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (by omega)),h⟩
  generalize wadd a b = c at sum
  unfold W at *
  rcases Nat.lt_or_ge a (2^255) with na | na <;> rcases Nat.lt_or_ge b (2^255) with nb | nb <;>
    rcases Nat.lt_or_ge c (2^255) with nc | nc <;>
    simp only [num,sltW,yes,no,na,nb,nc,small,Nat.not_le.mpr,not_false_eq_true,ite_true,ite_false,reduceCtorEq,W] <;>
    constructor <;> intro h <;> (try split at h) <;> (try split at h) <;> first | exact h.elim | omega

private theorem add_is (a b : I256) : (a + b : May I256) =
    if sltW (wadd a.val b.val) a.val = sltW b.val 0 then .ok ⟨wadd a.val b.val,Link.add_lt ..⟩
    else .error (Surface.panicPayload 0x11) := by
  have cut : (IntN.ofWord (wadd a.val b.val) : I256) = ⟨wadd a.val b.val,Link.add_lt ..⟩ :=
    (IntN.eqVal ..).mpr (Link.whole_add ..)
  show Surface.Checked.signedAdd a b = _
  unfold Surface.Checked.signedAdd
  show (if sltW (IntN.ofWord (wadd a.val b.val) : I256).val a.val ≠ _ then _ else
    Except.ok (IntN.ofWord (wadd a.val b.val) : I256)) = _
  rw [cut]
  by_cases h : sltW (wadd a.val b.val) a.val = sltW b.val 0
  · rw [ite_eq_left h,ite_eq_right (not_not_intro h)]
  · rw [ite_eq_right h,ite_eq_left h]; rfl

theorem add_num {a b c : I256} (h : (a + b : May I256) = .ok c) : num c.val = num a.val + num b.val := by
  rw [add_is] at h
  split at h
  · cases h; exact (sum_num a.bound b.bound).1 ‹_›
  · cases h

theorem add_fails {a b : I256} {e : List Nat} (h : (a + b : May I256) = .error e) :
    e = Surface.panicPayload 0x11 ∧ (num a.val + num b.val < -2^255 ∨ 2^255 ≤ num a.val + num b.val) := by
  rw [add_is] at h
  split at h
  · cases h
  · cases h; exact ⟨rfl,(sum_num a.bound b.bound).2 ‹_›⟩

theorem owe_ends (allowed : Allowed) (cd : TxCall) (s : Own) (who : Address) (amount : I256) :
    let slot := hashPair cd who.val 2
    let sum := num (s.slot slot % W) + num amount.val
    Run.wp allowed ((owe who amount >>= fun _ => pure []) cd s) fun
      | .returns out t => out = [] ∧ num (t.slot slot) = sum ∧ ∀ other, other ≠ slot → t.slot other = s.slot other
      | .reverts e => e = Surface.panicPayload 0x11 ∧ (sum < -2^255 ∨ 2^255 ≤ sum)
      | .halts => cd.static = true
      | _ => False := by
  simp only [owe, tx_storage, tx_wp, tx_frame]
  refine ⟨fun c is => ⟨id,fun _ => ⟨add_num is,fun other apart => ?_⟩⟩,fun e is => add_fails is⟩
  rw [ite_eq_right apart]

/-- info: 'SignedSpec.owe_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms owe_ends

end SignedSpec
