/- Characterize every successful return through the canonical ABI guards. -/
import Entry

open leanXMSS Tarn Tarn.Surface
namespace Bridge

theorem scheme_verifier (b : Fin 33) (pk : Spec.Bytes) (m : Vector _root_.UInt8 Spec.MSG_LEN)
    (sig : Spec.Bytes) :
    (Spec.scheme b).verify pk m sig = Spec.verify pk m.toList sig := rfl

def ValidABI (cd : Call) : Prop :=
  Tarn.callValue cd = 0 ∧ dataSize cd = 2596 ∧ wshr 224 (cd.word 0) = 0xde8f50a1 ∧
  (cd.word 4 = 96 ∧ cd.word 36 = 192) ∧ cd.word 68 = 288 ∧
  (cd.word 100 = 40 ∧ cd.word 196 = 40) ∧ cd.word 292 = 2264 ∧
  (wshr 64 (cd.word 172) = 0 ∧ wshr 64 (cd.word 268) = 0) ∧ wshr 192 (cd.word 2588) = 0

private theorem revert_view (cd : Call) :
    (throw [] : View Unit) cd = .error [] := rfl

private theorem pass {p : Prop} [Decidable p] {x : May (List Nat)} {ys : List Nat} :
    (if p then Except.error [] else x) = .ok ys ↔ ¬ p ∧ x = .ok ys := by
  split <;> simp_all

theorem decode (cd : Call) (ys : List Nat) :
    _root_.verify cd = .ok ys ↔ ValidABI cd ∧ [accepts cd] = ys := by
  have value : (@Tarn.Surface.callValue ⟨cd⟩ == 0) = decide (Tarn.callValue cd = 0) := rfl
  simp only [_root_.verify, bind, pure, Except.bind, Except.pure, View.calldataLength,
    View.callValue, readU32, View.context, value, opShr, ite_apply, revert_view, pass,
    Bool.not_eq_true', decide_eq_true_eq, Bool.eq_false_iff, not_not,
    Bool.and_eq_true, beq_iff_eq, Except.ok.injEq, ValidABI, and_assoc]

theorem entry_equiv_upstream (cd : Call) (abi : ValidABI cd) (oracle : Matches cd) :
    _root_.verify cd = .ok [(run concrete
      (Spec.verify (publicKey cd) (payload cd) (signature cd))).toNat] :=
  (decode cd _).mpr ⟨abi, by rw [accepts_equiv_upstream cd oracle]⟩

end Bridge
