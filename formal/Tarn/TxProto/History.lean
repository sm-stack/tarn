/- A reply extends the history without changing any live old value.
   SymStore snapshots and return buffers advance independently. -/
import Tarn.TxProto.Store

namespace Tarn.TxProto

structure Extends (e e' : Env) (gen retId : Nat) : Prop where
  cd : e'.cd = e.cd
  count : e'.count = e.count
  world : ∀ i, i ≤ gen → e'.worlds i = e.worlds i
  data : ∀ i, i ≤ retId → e'.replies i = e.replies i

theorem reply_extends (e : Env) (gen retId : Nat) (d : List Nat) :
    Extends e (e.reply retId d) gen retId :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ h => ite_eq_right (by omega)⟩

theorem success_extends (e : Env) (gen retId : Nat) (s : Own) (d : List Nat) :
    Extends e (e.success gen retId s d) gen retId :=
  ⟨rfl, rfl, fun _ h => ite_eq_right (by omega), fun _ h => ite_eq_right (by omega)⟩

variable {e e' : Env} {gen retId : Nat}

theorem Extends.live (h : Extends e e' gen retId) :
    (∀ w : Sym, w.scoped gen retId = true → w.den e' = w.den e) ∧
    (∀ m : Mem, m.scoped gen retId = true → m.den e' = m.den e) := by
  apply Sym.den.mutual_induct e
  all_goals
    intros
    simp only [Sym.scoped, Mem.scoped, Bool.and_eq_true, decide_eq_true_eq] at *
    try simp_all only [Sym.den, Mem.den, ↓reduceIte, h.cd, h.count, h.world, h.data]

theorem Extends.stack (h : Extends e e' gen retId) {st : List Sym}
    (ok : st.all (Sym.scoped gen retId) = true) :
    st.map (Sym.den e') = st.map (Sym.den e) :=
  List.map_congr_left fun w hw => h.live.1 w (List.all_eq_true.mp ok w hw)

theorem Extends.store (h : Extends e e' gen retId) {s : SymStore} (ok : s.scoped gen retId = true) :
    s.den e' = s.den e := by
  induction s <;> simp only [SymStore.scoped, Bool.and_eq_true, decide_eq_true_eq] at ok
  · exact h.world _ ok
  all_goals
    rename_i ih
    rw [SymStore.den, SymStore.den, ih ok.1.1, h.live.1 _ ok.2]
    first | rw [h.stack ok.1.2] | rw [h.live.1 _ ok.1.2]

end Tarn.TxProto
