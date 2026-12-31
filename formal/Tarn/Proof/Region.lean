import Tarn.Proof.Frame

namespace Tarn.Kernel

variable {μ : Nat}

theorem aroot_len {cd : Call} {L : Loops} {env : Env} {g : List Node} {c : Ctx} (hc : CtxOk g c) :
    ∀ (fuel a : Nat), (aden μ cd L env g (aroot c fuel a)).length = (aden μ cd L env g a).length
  | 0, _ => rfl
  | fuel + 1, a => by
      simp only [aroot]
      split
      · rename_i b i v hn
        split
        · rename_i hlt
          rw [aroot_len hc fuel b, aden_aset μ cd L env g (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2, setAt_length]
        · rfl
      · rename_i t x y hn
        split
        · rename_i hlt
          rw [aden_aite μ cd L env g (ctx_node hc hn) hlt.1 hlt.2.1 hlt.2.2.1]
          split
          · rename_i zero
            rcases hlt.2.2.2 with h | h
            · rw [isNum_sound hc h] at zero; contradiction
            · rw [h, aroot_len hc fuel y]
          · rw [aroot_len hc fuel x]
        · rfl
      · rename_i b off hn
        split
        · rename_i hlt
          rw [aroot_len hc fuel b, aden_acopy μ cd L env g (ctx_node hc hn) hlt.1 hlt.2, List.length_map,
            List.length_range]
        · rfl
      · rfl

theorem loadWord_zero {mem : Nat → Nat} {o : Nat} (h : ∀ q, q < 32 → mem (o + q) = 0) : loadWord mem o = 0 := by
  have e : loadWord mem o = loadWord (fun _ => 0) 0 := by
    unfold loadWord
    exact congrArg (fun l => beNat l 0)
      (bytesAt_congr (f := mem) (g := fun _ => 0) 32 o 0 (fun i hi => by rw [h i hi]))
  rw [e]
  decide

end Tarn.Kernel
