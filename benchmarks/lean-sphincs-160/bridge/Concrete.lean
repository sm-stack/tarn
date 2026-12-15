module
public import VerifySpec

@[expose] public section
open OracleComp OracleSpec leanSphincs leanSphincs.Model

namespace Bridge

-- The verifier never requests a sample or a backward permutation.
def concrete : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n+1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

theorem concrete_forward : Forward concrete := by
  intro x
  simp only [run, queryPermutation, simulateQ_spec_query]
  rfl

end Bridge
