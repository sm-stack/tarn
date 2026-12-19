/- Relate a single transcript step to the check and next claim of
   ArkLib's eq-factored weighted sumcheck. -/
import Round

open Airbender Sumcheck
namespace AirBridge
variable (G : Summand F 2) {k : ℕ}

theorem eqFactor_weight (g : G.Stmt k) (τ : Fin k → F) (i : Fin k)
    (a z : ℕ) (ha : a < p) (hz : τ i = z) :
    (eqFactor a z : F) = (1-(a : F))*G.eqFactored.weight (g, τ) i 0 +
      (a : F)*G.eqFactored.weight (g, τ) i 1 := by
  rw [eqFactor_eq a z ha, G.eqFactored_weight, add_comm]
  simp [hz]

theorem sumcheck_round (x : G.eqFactored.Stmt (k+1)) (o : (G.eqFactored.Oracle (k+1)).Data)
    (v z b c r : ℕ) (hz : x.2 0 = z) (hv : v < p) (hb : b < p) (hc : c < p) :
    let result := (G.eqFactored.roundWith (Codec.omitCoeff 0) k Unit ((v : F), x)).eval
      o ⟨![(b : F), (c : F)], (r : F), ⟨⟩⟩
    result.1 = [⟨"sum", true⟩] ∧
      result.2.1.1 = (roundEval r (roundConstant v z b c) b c : F) := by
  constructor
  · exact G.eqFactored.check_roundWith_of_determines _ _ _ _ _
      (G.eqFactored_omitCoeff_zero_determines x) _ _ _
  · rw [WeightedSummand.eval_roundWith, G.rule_eqFactored, hz]
    exact (round_eval v z b c r hv hb hc).symm

end AirBridge
