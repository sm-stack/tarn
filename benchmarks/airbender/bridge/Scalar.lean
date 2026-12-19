/- The scalar fold at every pair in an interleaved message. The protocol
   bounds retain ArkLib's product encoding and challenge hypotheses. -/
import Arithmetic
import Ark

open Airbender Whir
namespace AirBridge

variable {ι : Type} [Fintype ι] {c : ℕ}

theorem scalar_fold (j : ℕ) (r : ℕ) (m : Fin (2^(j+c+1)) → ℕ)
    (hm : ∀ i, m i < p) (i : Fin (2^(j+c))) :
    (interpolate r (m ⟨2*i.val, by rw [pow_succ]; omega⟩)
      (m ⟨2*i.val+1, by rw [pow_succ]; omega⟩) : F) =
    (FoldingRound.scalar F ι c).foldMessage (j := j) PUnit.unit (r : F)
      (fun k => (m k : F)) i :=
  interpolate_eq _ _ _ (hm _) (hm _)

theorem scalar_security (E : ProductEncoding F c ι) :
    (FoldingRound.scalar F ι c).SecurityProperties E
      (fun j d A => interleavedScalarMcaError E.dom (2^j) d A 0) :=
  FoldingRound.scalar_securityProperties E

theorem eqKernel_eq (a z : ℕ) (ha : a < p) :
    (eqFactor a z : F) = eqKernel ![(a : F)] ![(z : F)] := by
  rw [eqFactor_eq a z ha, eqKernel, Fin.prod_univ_one]
  rfl

end AirBridge
