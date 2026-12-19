/- Identify the GKR quadratic with the polynomial decoded from the two
   transmitted coefficients by ArkLib's Gruen codec. -/
import Arithmetic
import Ark

open Airbender Sumcheck Sumcheck.Impl.Representation
namespace AirBridge

noncomputable def decoded (v z b c : ℕ) : Message F 2 :=
  (Codec.omitCoeff 0 : Codec F 2).decode (Rule.gruen z) v ![(b : F), (c : F)]

theorem constant_coeff (v z b c : ℕ) (hv : v < p) (hb : b < p) (hc : c < p) :
    (roundConstant v z b c : F) = (decoded v z b c).val.coeff 0 := by
  rw [(constant_eq v z b c hv hb hc).1, decoded,
    Codec.omitCoeff_zero_decode_gruen_coeff_zero, Fin.sum_univ_two]
  rfl

theorem round_check (v z b c : ℕ) :
    (Rule.gruen (z : F)).apply (decoded v z b c) = (v : F) :=
  Codec.omitCoeff_zero_determines_gruen (deg := 2) _ _ _

theorem round_eval (v z b c r : ℕ) (hv : v < p) (hb : b < p) (hc : c < p) :
    (roundEval r (roundConstant v z b c) b c : F) =
      evaluate F 2 (decoded v z b c) r := by
  have coeff := Codec.omitCoeff_decode_coeff_succAbove (0 : Fin 3)
    (Rule.gruen (z : F)) v ![(b : F), (c : F)]
  have h₁ : (decoded v z b c).val.coeff 1 = (b : F) := coeff 0
  have h₂ : (decoded v z b c).val.coeff 2 = (c : F) := coeff 1
  rw [eval_eq _ _ _ _ (constant_eq v z b c hv hb hc).2 hb,
    constant_coeff v z b c hv hb hc, evaluate_eq_sum_coeff, Fin.sum_univ_three]
  change _ = (decoded v z b c).val.coeff 0 * (r : F)^0 +
    (decoded v z b c).val.coeff 1 * (r : F)^1 + (decoded v z b c).val.coeff 2 * (r : F)^2
  rw [h₁, h₂]
  ring

end AirBridge
