import Bridge.Bytes

namespace Osaka
open EthLib.Base EthLib.Execution.Evm Adder

def width (b : Nat) := if 95 ≤ b ∧ b ≤ 127 then b - 95 else 0

theorem front (b : ByteArray) {p : Nat} (h : p < b.size) :
    (bytes b).drop p = b[p].toNat :: (bytes b).drop (p+1) := by
  rw [List.drop_eq_getElem_cons (by simpa : p < (bytes b).length)]
  simp [bytes, ByteArray.getElem_eq_getElem_data]

def pushWidth (b : UInt8) := match EthLib.Execution.Evm.Op.decode b with
  | some (.push n) => n.val
  | _ => 0

set_option maxHeartbeats 2000000 in
theorem width_eq : ∀ i : Fin 256, pushWidth (UInt8.ofNat i.val) = width i.val := by
  decide +kernel

theorem next_pc (b : ByteArray) {p : Nat} (h : p < b.size) :
    nextOpcode b p = p + 1 + width b[p].toNat := by
  have hw := width_eq ⟨_, b[p].toNat_lt⟩
  dsimp only at hw
  rw [UInt8.ofNat_toNat] at hw
  rw [nextOpcode, byteAtOrZero, dite_eq_left h, ← hw, pushWidth]
  cases EthLib.Execution.Evm.Op.decode b[p] with
  | none => rfl
  | some op => cases op <;> first | rfl | exact Nat.add_right_comm _ _ _

private theorem skip (l : List Nat) (p n : Nat) :
    jumpdests l p n = jumpdests (l.drop n) (p+n) 0 := by
  induction n generalizing p l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [jumpdests]
    | cons x l =>
      rw [jumpdests, ih, List.drop_succ_cons, show p+1+n=p+(n+1) by omega]

private theorem scan (b : ByteArray) {p : Nat} (h : p < b.size) :
    jumpdests ((bytes b).drop p) p 0 =
      (if b[p] = JUMPDEST then [p] else []) ++
      jumpdests ((bytes b).drop (nextOpcode b p)) (nextOpcode b p) 0 := by
  rw [front b h, jumpdests, skip, List.drop_drop, next_pc b h]
  have hb : b[p].toNat = 91 ↔ b[p] = JUMPDEST := UInt8.toNat_inj (b := JUMPDEST)
  unfold width
  simp only [hb]
  split <;> rfl

private theorem mark (b : ByteArray) (d p fuel : Nat) (flags : Vector Bool b.size)
    (bound : b.size ≤ p + fuel) :
    isValidJumpDest (markJumpDestsFrom b fuel p flags).toArray d = true ↔
    d ∈ jumpdests ((bytes b).drop p) p 0 ∨ isValidJumpDest flags.toArray d = true := by
  induction fuel generalizing p flags with
  | zero => simp [markJumpDestsFrom, List.drop_eq_nil_of_le (by simpa using bound : (bytes b).length ≤ p), jumpdests]
  | succ n ih =>
    rw [markJumpDestsFrom]
    split
    · rename_i hp
      rw [ih _ _ (by rw [next_pc b hp]; omega), scan b hp, List.mem_append]
      split
      · have flag : isValidJumpDest (flags.set p true hp).toArray d = true ↔
            d = p ∨ isValidJumpDest flags.toArray d = true := by
          by_cases hd : d < b.size
          · have get (v : Vector Bool b.size) : isValidJumpDest v.toArray d = v[d] := by
              unfold isValidJumpDest Array.getD
              rw [dite_eq_left (by simpa)]
              rfl
            rw [get, get, Vector.getElem_set]
            rw [eq_comm (a := d) (b := p)]
            split <;> simp [*]
          · simp [isValidJumpDest, Array.getD, hd, show d ≠ p by omega]
        rw [flag, List.mem_singleton]
        simp [or_assoc, or_left_comm]
      · simp
    · simp [List.drop_eq_nil_of_le (by rw [length_bytes]; omega : (bytes b).length ≤ p), jumpdests]

theorem dest_eq (b : ByteArray) (d : Nat) :
    isDest (bytes b) d = isValidJumpDest (validJumpDestinations b) d := by
  have elem_iff (l : List Nat) : elem d l = true ↔ d ∈ l := by
    induction l with
    | nil => simp [elem]
    | cons a t ih => rw [elem, List.mem_cons]; split <;> simp [*] <;> grind
  rw [Bool.eq_iff_iff, isDest, elem_iff, validJumpDestinations, mark _ _ _ _ _ (by omega)]
  have hf : isValidJumpDest (Vector.replicate b.size false).toArray d = false := by
    unfold isValidJumpDest Array.getD
    split
    · rename_i h
      exact Vector.getElem_replicate (by simpa using h : d < b.size)
    · rfl
  rw [hf]; simp

end Osaka
