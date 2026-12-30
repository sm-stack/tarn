/- The laws of the monad `Tx`. No statement reads them. -/
import Tarn.Tx.Run

namespace Tarn.Tx

variable {α β γ : Type}

theorem Run.bind_pure (r : RunWith α) : bind r .pure = r := by
  induction r <;> simp only [bind, *]

theorem Run.bind_assoc (r : RunWith α) (k : α → Own → RunWith β)
    (g : β → Own → RunWith γ) :
    bind (bind r k) g = bind r (fun x s => bind (k x s) g) := by
  induction r <;> simp only [bind, *]

theorem Tx.pure_bind (a : α) (k : α → Tx β) :
    (pure a >>= k) = k a := by rfl

theorem Tx.bind_pure (x : Tx α) : (x >>= pure) = x := by
  funext cd s
  exact Run.bind_pure (x cd s)

theorem Tx.bind_assoc (x : Tx α) (k : α → Tx β) (g : β → Tx γ) :
    ((x >>= k) >>= g) = (x >>= fun a => k a >>= g) := by
  funext cd s
  exact Run.bind_assoc (x cd s) (fun a => k a cd) (fun b => g b cd)

instance lawfulTx : LawfulMonad Tx := LawfulMonad.mk' Tx
  (fun x => Tx.bind_pure x) Tx.pure_bind Tx.bind_assoc

end Tarn.Tx
