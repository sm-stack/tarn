/- What a state reads after the writes of a call: the written slot has the
   written word, and other slots, transient words and logs stay. A packed
   field reads the word its setter took, and its neighbours what they did.
   Mapping slots are hashes, so a claim about several of them carries a
   hypothesis `[k₁, k₂, …].Pairwise (· ≠ ·)` over the slots that the call
   touches, and `simp only [tx_apart] at h` reads the inequalities off it.
   `tx_storage` in a simp list opens what `storage!` and `struct!` define. For
   proofs about a source. -/
import Tarn.Tx.RuleSets
import Tarn.Tx.Schema
import Tarn.Tx.PackedProof
import Tarn.Tx.Normalize
import Tarn.Surface.PlainProps

namespace Tarn.Tx
open Kernel

open Lean Meta in
/-- Whether `storage!` or `struct!` defines `c`: a getter or a setter, the
    handle of a struct, or the slot or the word of a field that has these. -/
def generated (env : Environment) (c : Name) : Bool :=
  let known := accessors.getState env
  let field (n : Name) := known.contains (n ++ `get) || known.contains (n ++ `getAt)
  match c with
  | .str p "of" => field p
  | .str _ s => [`get,`set,`getAt,`setAt,`at].contains (.mkSimple s) && known.contains c || field c ||
    (env.find? c).any (·.type.isConstOf ``StorageVector)
  | _ => false

open Lean Meta in
/-- Opens every name that `storage!` and `struct!` define, so that a proof
    does not list them: `simp only [deposit, tx_storage, tx_wp, tx_frame]`. -/
dsimproc_decl tx_storage (_) := fun e => do
  let some c := e.getAppFn.constName? | return .continue
  unless generated (← getEnv) c do return .continue
  let some e ← withDefault (unfoldDefinition? e) | return .continue
  return .visit e

variable {s : Own} {k q v : Nat} {l : Log}

/-! ### The state -/

namespace Own
@[tx_frame] theorem slot_sstore : (s.sstore k v).slot q = if q = k then v else s.slot q := rfl
@[tx_frame] theorem slot_tstore : (s.tstore k v).slot q = s.slot q := rfl
@[tx_frame] theorem slot_emit : (s.emit l).slot q = s.slot q := rfl
@[tx_frame] theorem temp_sstore : (s.sstore k v).temp q = s.temp q := rfl
@[tx_frame] theorem temp_tstore : (s.tstore k v).temp q = if q = k then v else s.temp q := rfl
@[tx_frame] theorem temp_emit : (s.emit l).temp q = s.temp q := rfl
@[tx_frame] theorem logs_sstore : (s.sstore k v).logs = s.logs := rfl
@[tx_frame] theorem logs_tstore : (s.tstore k v).logs = s.logs := rfl
@[tx_frame] theorem logs_emit : (s.emit l).logs = s.logs ++ [l] := rfl
@[tx_frame] theorem balance_sstore : (s.sstore k v).store.balance = s.store.balance := rfl
@[tx_frame] theorem balance_tstore : (s.tstore k v).store.balance = s.store.balance := rfl
@[tx_frame] theorem balance_emit : (s.emit l).store.balance = s.store.balance := rfl

/-! What an answer leaves is the store that it brought. -/
@[tx_frame] theorem slot_after {st : Store} {ls : List Log} : (s.afterCall st ls).slot q = st.slot q := rfl
@[tx_frame] theorem temp_after {st : Store} {ls : List Log} : (s.afterCall st ls).temp q = st.temp q := rfl
@[tx_frame] theorem logs_after {st : Store} {ls : List Log} : (s.afterCall st ls).logs = s.logs ++ ls := rfl
end Own

attribute [tx_frame] ite_true ite_false Nat.mod_mod Nat.zero_mod List.append_nil ne_eq
  not_true_eq_false not_false_eq_true
  true_and and_true false_and and_false true_or or_true false_or or_false and_self implies_true forall_const
attribute [tx_frame_proc] Nat.reduceAdd Nat.reduceSub Nat.reduceMul Nat.reduceDiv Nat.reduceMod Nat.reducePow
  Nat.reduceLog2 Nat.reduceLT Nat.reduceLeDiff Nat.reduceEqDiff reduceIte reduceCtorEq

/-! ### Slots of mappings -/

/-- Every slot of the list differs from the first, whichever way round a read
    after a write compares them. -/
@[tx_apart] theorem apart_cons {k : Nat} {ks : List Nat} :
    (k :: ks).Pairwise (· ≠ ·) ↔ (∀ q ∈ ks, k ≠ q ∧ q ≠ k) ∧ ks.Pairwise (· ≠ ·) := by
  rw [List.pairwise_cons]
  exact and_congr_left' ⟨fun h q m => ⟨h q m,(h q m).symm⟩,fun h q m => (h q m).1⟩

attribute [tx_apart] List.Pairwise.nil List.forall_mem_cons List.not_mem_nil false_implies implies_true and_true ne_eq
attribute [tx_frame] List.mem_cons List.not_mem_nil not_or or_false

/-! The slots of one struct in a mapping are its first slot and what follows.
They differ whatever the hash is. Those of two structs are for the hypothesis. -/

theorem offset_same (b i j : Nat) : wadd b i = wadd b j ↔ i % W = j % W := by
  unfold wadd W
  exact ⟨fun h => by omega,fun h => by omega⟩
@[tx_frame] theorem offset_first (cd : TxCall) (k b i : Nat) : (wadd (hashPair cd k b) i = hashPair cd k b) ↔ i % W = 0 := by
  have : hashPair cd k b < W := Nat.mod_lt _ (by decide)
  unfold wadd W at *
  exact ⟨fun h => by omega,fun h => by omega⟩
@[tx_frame] theorem first_offset (cd : TxCall) (k b i : Nat) : (hashPair cd k b = wadd (hashPair cd k b) i) ↔ i % W = 0 :=
  eq_comm.trans (offset_first cd k b i)
attribute [tx_frame] offset_same

/-! ### Words -/

@[tx_frame] theorem word_mod {d : Domain} (a : Word256 d) : a.val % W = a.val := Nat.mod_eq_of_lt a.bound
@[tx_frame] theorem word_literal {d : Domain} (n : Nat) :
    (no_index (OfNat.ofNat n) : Word256 d).val = OfNat.ofNat n % 2^256 := (rfl)
-- For literals: slots of fields, and the 1 of a lock.
@[tx_frame] theorem lt_word {n : Nat} (h : n < 2^256) : n < W := h
@[tx_frame] theorem one_mod_word : 1 % W = 1 := (rfl)
@[tx_frame] theorem address_mod (a : Address) : a.val % W = a.val :=
  Nat.mod_eq_of_lt (Nat.lt_trans a.bound (by decide))
@[tx_frame] theorem sub_mod_word (a b : Nat) : (a % W - b) % W = a % W - b :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.mod_lt _ (by decide)))

attribute [tx_frame] Nat.mod_eq_of_lt

theorem address_val {n : Nat} (h : n < 2^160) : (Address.ofWord n).val = n := and_mask 160 n h
@[tx_frame] theorem address_same (a : Address) : Address.ofWord a.val = a := by
  have := address_val a.bound
  cases a
  simp only [Address.ofWord] at *
  congr
@[tx_frame low] theorem address_word (n : Nat) : (Address.ofWord n).val = n % 2^160 := and_low 160 n
@[tx_frame] theorem address_low (a : Address) :
    a.val % 1461501637330902918203684832716283019655932542976 = a.val := Nat.mod_eq_of_lt a.bound
@[tx_frame] theorem address_cut (n : Nat) : n % 1461501637330902918203684832716283019655932542976 % W =
    n % 1461501637330902918203684832716283019655932542976 :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
@[tx_frame] theorem sender_mod (cd : TxCall) :
    cd.sender % 1461501637330902918203684832716283019655932542976 = cd.sender := sender_mask cd
@[tx_frame] theorem field_lt {shift mask w n : Nat} (h : mask < n) : fieldOf shift mask w < n :=
  Nat.lt_of_le_of_lt Nat.and_le_right h
@[tx_frame] theorem flag_true : boolWord true = 1 := rfl
@[tx_frame] theorem flag_false : boolWord false = 0 := rfl
@[tx_frame] theorem flag_same (b : Bool) : decide (boolWord b = 1) = b := by cases b <;> decide

/-! ### Packed fields

The numbers of a declared layout are literals, so `simp` computes what each
rule asks of them. `mask + 1` is a power of two where it divides `2^256`, and
`(2^256 - 1 - keep) / 2^at_` is the mask of the field that `keep` clears. -/

private theorem power {k d : Nat} (h : d ∣ 2^k) : ∃ n, d = 2^n := by
  induction k generalizing d with
  | zero => exact ⟨0,Nat.dvd_one.mp h⟩
  | succ k ih =>
    rcases Nat.mod_two_eq_zero_or_one d with even | odd
    · obtain ⟨e,rfl⟩ := Nat.dvd_of_mod_eq_zero even
      rw [Nat.pow_succ,Nat.mul_comm (2^k)] at h
      obtain ⟨n,rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
      exact ⟨n+1,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    · have c : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,odd,Nat.gcd_one_left]
      rw [Nat.pow_succ] at h
      exact ih (c.dvd_of_dvd_mul_right h)

private theorem width {mask : Nat} (ones : 2^256 % (mask+1) = 0) (pos : 0 < mask) :
    ∃ n, 0 < n ∧ mask = 2^n - 1 ∧ mask + 1 = 2^n := by
  obtain ⟨n,e⟩ := power (Nat.dvd_of_mod_eq_zero ones)
  refine ⟨n,?_,by omega,e⟩
  cases n with
  | zero => omega
  | succ => exact Nat.succ_pos _

private theorem below {s n k : Nat} (h : 2^n * 2^s ≤ 2^k) : s + n ≤ k := by
  rw [← Nat.pow_add,Nat.add_comm] at h
  refine Nat.le_of_not_lt fun lt => ?_
  have up : 2^(k+1) ≤ 2^(s+n) := Nat.pow_le_pow_right (by decide) lt
  have := Nat.two_pow_pos k
  rw [Nat.pow_succ] at up
  omega

-- `(rfl)` keeps `simp` from rewriting under `decide` by definition, which
-- would leave behind the instance of the old proposition.
@[tx_frame] theorem field_spelled (shift mask w : Nat) : wand (wshr shift w) mask = fieldOf shift mask w := (rfl)
@[tx_frame] theorem field_word (shift mask : Nat) (w : U256) :
    (U256.field shift mask w).val = fieldOf shift mask w.val := (rfl)
@[tx_frame] theorem field_zero (shift mask : Nat) (w : U256) :
    U256.field shift mask w = 0 ↔ fieldOf shift mask w.val = 0 :=
  ⟨fun h => congrArg Word256.val h,fun h => by
    show U256.field shift mask w = ⟨0,_⟩
    unfold U256.field
    congr⟩
@[tx_frame] theorem field_address (shift w : Nat) :
    (Address.ofWord (wshr shift w)).val = fieldOf shift (2^160-1) w := (rfl)

@[tx_frame] theorem field_mod {shift keep w v : Nat} (h : keep < 2^256) :
    withField shift keep w v % W = withField shift keep w v := Nat.mod_eq_of_lt (withField_lt h)

/-- A field reads what was put in it. -/
@[tx_frame] theorem field_set {shift mask keep w v : Nat} (pos : 0 < mask) (ones : 2^256 % (mask+1) = 0)
    (fit : (mask+1) * 2^shift ≤ 2^256) (clear : keep = 2^256 - 1 - mask * 2^shift) (le : v ≤ mask) :
    fieldOf shift mask (withField shift keep w v) = v := by
  obtain ⟨n,p,e,up⟩ := width ones pos
  exact field_same n ⟨below (up ▸ fit),p,e,e ▸ clear⟩ (by omega)

/-- A field reads the same after a write of another. -/
@[tx_frame] theorem field_kept {at_ keep shift mask w v : Nat}
    (pos : 0 < (2^256 - 1 - keep) / 2^at_) (ones : 2^256 % ((2^256 - 1 - keep) / 2^at_ + 1) = 0)
    (fit : ((2^256 - 1 - keep) / 2^at_ + 1) * 2^at_ ≤ 2^256)
    (clear : keep = 2^256 - 1 - (2^256 - 1 - keep) / 2^at_ * 2^at_)
    (pos' : 0 < mask) (ones' : 2^256 % (mask+1) = 0) (fit' : (mask+1) * 2^shift ≤ 2^256)
    (apart : (mask+1) * 2^shift ≤ 2^at_ ∨ ((2^256 - 1 - keep) / 2^at_ + 1) * 2^at_ ≤ 2^shift)
    (le : v ≤ (2^256 - 1 - keep) / 2^at_) :
    fieldOf shift mask (withField at_ keep w v) = fieldOf shift mask w := by
  generalize (2^256 - 1 - keep) / 2^at_ = other at *
  obtain ⟨n,p,e,up⟩ := width ones pos
  obtain ⟨m,_,e',up'⟩ := width ones' pos'
  exact field_other n m ⟨below (up ▸ fit),p,e',e ▸ clear,below (up' ▸ fit'),
    apart.imp (fun h => below (up' ▸ h)) fun h => below (up ▸ h)⟩ (by omega)

/-- The bounds that a field's own type gives. A narrow integer has its from the
    setter's check. -/
@[tx_frame] theorem flag_le {n : Nat} (b : Bool) (h : 1 ≤ n) : boolWord b ≤ n :=
  Nat.le_trans (by cases b <;> decide) h
@[tx_frame] theorem address_le (a : Address) : a.val ≤ 1461501637330902918203684832716283019655932542975 :=
  Nat.le_of_lt_succ a.bound

end Tarn.Tx
