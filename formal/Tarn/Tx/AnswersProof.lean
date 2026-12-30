/- Lemmas about `Run.wp` and `Own.Same`. No statement reads them. -/
import Tarn.Tx.Answers
import Tarn.Tx.RunProof

namespace Tarn.Tx

/-- Fewer answers and a weaker postcondition keep it. -/
theorem Run.wp_mono {allowed fewer : Allowed} {r : Run} {post post' : Resolved → Prop}
    (sub : ∀ q s a, fewer q s a → allowed q s a) (imp : ∀ x, post x → post' x)
    (h : r.wp allowed post) : r.wp fewer post' := by
  induction r with
  | ask q s k ih => exact fun a ok => ih a (h a (sub q s a ok))
  | _ => exact imp _ h

/-- What holds at every question can be used of every answer. -/
theorem Run.wp_asks {allowed : Allowed} {P : Question → Own → Prop} {r : Run}
    {post : Resolved → Prop} (asks : r.allAsks P) (h : r.wp allowed post) :
    r.wp (fun q s a => P q s → allowed q s a) post := by
  induction r with
  | ask q s k ih => exact fun a ok => ih a (asks.2 a) (h a (ok asks.1))
  | _ => exact h

theorem Own.Same.refl {s : Own} : Own.Same s s := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
theorem Own.Same.trans {s t u : Own} (h : Own.Same s t) (k : Own.Same t u) : Own.Same s u :=
  ⟨fun q lt => (k.slot q lt).trans (h.slot q lt),fun q lt => (k.temp q lt).trans (h.temp q lt)⟩
theorem Own.Same.symm {s t : Own} (h : Own.Same s t) : Own.Same t s :=
  ⟨fun q lt => (h.slot q lt).symm,fun q lt => (h.temp q lt).symm⟩

end Tarn.Tx
