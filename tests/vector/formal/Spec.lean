/- What a method that writes a vector leaves, for every caller, state and
   index: only slots of the element that it names change, and an index past the
   end commits nothing. The slots are literal, so nothing is assumed of the
   hash. -/
import Main
import Tarn.Tx.Rules
import Tarn.Tx.Frame

open Tarn hiding dispatch
open Tarn.Tx Surface

namespace Spec
variable {allowed : Allowed} (i : U256) (cd : TxCall) (s : Own)

/-- `appoint` writes the slot of one guardian. Every other slot of the account
    stays, so the other vectors and the field behind them do too. -/
theorem appoint_writes_one (who : Address) :
    Run.wp allowed ((appoint i who >>= fun _ => pure [] : Tx (List Nat)) cd s) fun
      | .returns _ t => i.val < 5 ∧ t.slot (65544 + i.val) = who.val ∧ ∀ q, q ≠ 65544 + i.val → t.slot q = s.slot q
      | .reverts e => 5 ≤ i.val ∧ e = panicPayload 0x32
      | .halts => cd.static = true
      | _ => False := by
  simp +contextual only [appoint, tx_storage, tx_wp, tx_frame, Nat.mul_one]

/-- `vote` writes the two slots of one checkpoint, and `since`, which shares
    the first with `votes`, stays. -/
theorem vote_writes_one (votes : U256) :
    let first := 65549 + i.val*2
    Run.wp allowed ((vote i votes >>= fun _ => pure [] : Tx (List Nat)) cd s) fun
      | .returns _ t => i.val < 4 ∧ votes.val < 2^192 ∧ Checkpoint.votes.of (t.slot first) = votes.val ∧
          Checkpoint.since.of (t.slot first) = Checkpoint.since.of (s.slot first % W) ∧
          ∀ q, q ≠ first → q ≠ Checkpoint.total first → t.slot q = s.slot q
      | .reverts e => (4 ≤ i.val ∧ e = panicPayload 0x32) ∨ (2^192 ≤ votes.val ∧ e = []) ∨ e = panicPayload 0x11
      | .halts => cd.static = true
      | _ => False := by
  have a (q : Nat) : ¬ wadd q 1 = q := by unfold wadd; omega
  have b (q : Nat) : ¬ q = wadd q 1 := fun h => a q h.symm
  simp only [vote, tx_storage, tx_wp, tx_frame, a, b]
  refine ⟨fun lt => ⟨fun _ => ⟨fun fits => ⟨fun h => h,fun _ => ⟨fun _ _ _ => ⟨fun _ => ⟨fun h => h,fun _ => ?_⟩,?_⟩,?_⟩⟩,?_⟩,?_⟩,?_⟩
  · exact ⟨lt,by omega,field_same 192 ⟨by decide,by decide,by decide,by decide⟩ (by omega),
      field_other 192 64 ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩ (by omega),
      fun q hq hq' => by rw [ite_eq_right hq',ite_eq_right hq]⟩
  · omega
  · omega
  · omega
  · omega
  · omega

/-- info: 'Spec.appoint_writes_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms appoint_writes_one
/-- info: 'Spec.vote_writes_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms vote_writes_one
end Spec
