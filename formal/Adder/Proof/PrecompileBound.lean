import Adder.Proof.Sound

namespace Adder

theorem pre_lt (cd : Call) (p : Precompile) (status : Bool) (input : List Nat) :
    Kernel.projectCall status (precompileWord cd p input) < W := by
  cases status
  · unfold precompileWord
    cases precompileBytes cd p input with
    | none => exact (by decide : 0 < W)
    | some out =>
      let bytes := ((out.take 32).map (· % 256) ++ List.replicate (32 - out.length) 0)
      have len : bytes.length = 32 := by simp [bytes]; omega
      have h := Kernel.beNat_lt bytes 0 0 (by
        intro x hx
        simp only [bytes, List.mem_append, List.mem_map, List.mem_replicate] at hx
        rcases hx with ⟨y, _, rfl⟩ | ⟨_, rfl⟩
        · exact Nat.mod_lt _ (by decide)
        · decide) (by decide)
      rw [len] at h
      exact h
  · cases precompileWord cd p input <;> first | exact (by decide : 0 < W) | exact (by decide : 1 < W)

theorem preAt_lt (cd : Call) (p : Precompile) (status : Bool) (input : List Nat) (lane : Nat) :
    Kernel.projectCall status (Kernel.preAt cd p input lane) < W := by
  cases lane with
  | zero => exact pre_lt ..
  | succ k =>
    rw [Kernel.preAt]
    cases status <;> cases precompileBytes cd p input
    · exact (by decide : 0 < W)
    · rename_i bs
      exact Kernel.loadWord_lt (fun i => bs.getD i 0) (32*k)
    · exact (by decide : 0 < W)
    · exact (by decide : 1 < W)

end Adder
