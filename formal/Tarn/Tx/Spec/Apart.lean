/- Slots of a mapping for a finite set of accounts, for a Spec. The model
   leaves the hash open, so a claim about several accounts has to say that
   their slots differ, which Solidity's layout takes for granted of Keccak-256.
   `ApartOn` says it for the accounts at hand and not for all 2^160 of them: of
   so many, some two share a slot if a hash of 256 bits behaves as a random one.

   No statement of a contract reads this file and compilation does not use it. -/
import Tarn.Tx.Frame
import Tarn.Tx.Invariants

namespace Tarn.Tx

/-- The value of each account in `hs` has `width` slots from `key` of it on.
    No two of them share one, and none is in `rest`, the slots of all else that
    a claim is about. No account is in `hs` twice, since its slots would be. -/
structure ApartOn (key : Nat → Nat) (width : Nat) (hs rest : List Nat) : Prop where
  accounts : hs.Pairwise fun a b => ∀ i, i < width → ∀ j, j < width → wadd (key a) i ≠ wadd (key b) j
  rest : ∀ a ∈ hs, ∀ i, i < width → wadd (key a) i ∉ rest

/-- The first slot, as the source names it. -/
theorem first_slot {q : Nat} (h : q < W) : wadd q 0 = q := Nat.mod_eq_of_lt h

namespace ApartOn
variable {key : Nat → Nat} {width : Nat} {hs rest : List Nat} {a b : Nat}

theorem ne (apart : ApartOn key width hs rest) (ha : a ∈ hs) (hb : b ∈ hs) (ne : a ≠ b) {i j : Nat}
    (hi : i < width) (hj : j < width) : wadd (key a) i ≠ wadd (key b) j := by
  have all := apart.accounts
  clear apart
  induction hs with
  | nil => cases ha
  | cons c l ih =>
    obtain ⟨here,more⟩ := List.pairwise_cons.mp all
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact absurd (ea.trans eb.symm) ne
    · exact ea ▸ here _ hb i hi j hj
    · exact eb ▸ (here _ ha j hj i hi).symm
    · exact ih ha hb more

theorem distinct (apart : ApartOn key width hs rest) (pos : 0 < width) : hs.Nodup :=
  apart.accounts.imp fun h e => h 0 pos 0 pos (by rw [e])

/-- What holds of some accounts holds of fewer. -/
theorem fewer (apart : ApartOn key width hs rest) {l rest' : List Nat} (sub : l.Sublist hs)
    (less : ∀ q ∈ rest', q ∈ rest) : ApartOn key width l rest' :=
  ⟨apart.accounts.sublist sub,fun a m i lt h => apart.rest a (sub.subset m) i lt (less _ h)⟩
end ApartOn

end Tarn.Tx
