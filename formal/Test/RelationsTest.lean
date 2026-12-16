import Adder.Proof.PrefixMul
import Adder.Proof.Relations

/-! Two word identities expressed as proof-layer relations. Neither test
    installs a checker rule. -/

namespace Adder.RelationsTest

/-- The first twelve bytes discard the cross term. The graph supplies x
    by masking an arbitrary input down to at most 32 bits. -/
theorem prefixMul (base x s t : Nat) (cut : Nat × Nat)
    (hb : Rel.upper base (2^32 - 1)) (hx : Rel.upper x (2^32 - 1))
    (hs : 160 ≤ s) (he : Rel.upper s 192) (ht : Rel.upper t (W - 1))
    (hz : t % 2^224 = 0) (hc : cut.1 + cut.2 ≤ 12) :
    Rel.maskedEq (Rel.cutMask cut.1 cut.2)
      (((2^128 ||| base) ||| x) * (2^s + t / 2^128))
      (t ||| ((base ||| x) <<< s)) := by
  -- The bounded x can serve as its own mask in the graph lemma.
  have h := PrefixMul.prefixBytes x base x t s cut.1 cut.2
    ⟨hb.lt (by decide), hx.lt (by decide), hs, he, ht.lt (by decide), hz, hc⟩
  rw [Nat.and_self, wor, wshl, ite_eq_left (Nat.lt_of_le_of_lt he (by decide))] at h
  refine (Rel.maskedEq.cut_mod _ _ _).trans ((Rel.maskedEq_cutMask_iff.mpr h).trans ?_)
  rw [Nat.shiftLeft_eq]
  exact (Rel.maskedEq.cut_mod _ _ _).symm.or_left t

/-- Move the mask and the shift together, including d = 0 and d = shift. -/
theorem wayStride (x shift d mask : Nat) (hd : d ≤ shift) :
    Rel.eq ((x >>> (shift - d)) &&& (mask <<< d)) (((x >>> shift) &&& mask) <<< d) := by
  refine (Rel.mask_shift _ _ _).trans ?_
  rw [Kernel.Simplify.clip_right, Nat.sub_add_cancel hd]
  rfl

/-- info: 'Adder.RelationsTest.prefixMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms prefixMul

/-- info: 'Adder.RelationsTest.wayStride' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wayStride

end Adder.RelationsTest
